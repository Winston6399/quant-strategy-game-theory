"""Build the 2016–2025 main-board CSI 300 monthly stock panel from pinned public inputs."""
import argparse
from collections import defaultdict
import hashlib
import json
import math
from pathlib import Path
import re
import struct
import zipfile

import numpy as np
import pandas as pd


SNAPSHOT = '50d6fbb35634eb858f0e665e4811cbcbdcaccfba1d1e0084e8b7227deae17757'
RECORD = np.dtype([('field','<u4'), ('date','<u4'), ('period','<u4'), ('value','<f8'), ('next','<u8')])
HEADER = struct.Struct('<8sII16sQ32s')
START, END = '2016-01-01', '2025-12-31'


def daily(z, symbol, field, n):
    values = np.frombuffer(z.read(f'cn_data/features/{symbol}/{field}.day.bin'), dtype='<f4')
    out = np.full(n, np.nan)
    offset = int(values[0])
    out[offset:offset + len(values) - 1] = values[1:]
    return out


def intervals(z, name):
    regions = defaultdict(list)
    for line in z.read(f'cn_data/instruments/{name}.txt').decode().splitlines():
        code, start, end = line.split()
        regions[code].append((start, end))
    return regions


def financials(z, symbol, signals, ids):
    """Fold only already published vintages into the latest report available at each cutoff."""
    entry = f'cn_data/financial/{symbol}/pit.data'
    if entry not in z.NameToInfo:
        return [(math.nan, None, None)] * len(signals)
    content = z.read(entry)
    magic, version, size, _, count, digest = HEADER.unpack_from(content)
    payload = content[HEADER.size:]
    if (magic,version,size)!=(b'QLPITD2\0',2,RECORD.itemsize) or len(payload)!=count*size or hashlib.sha256(payload).digest()!=digest:
        raise ValueError(f'Corrupt PIT data for {symbol}')
    recs = np.frombuffer(payload, RECORD)
    recs = np.sort(recs[np.isin(recs['field'], ids)], order=['date','period','field'])
    results, by_period, i = [], defaultdict(dict), 0
    for sig in signals:
        date = int(sig.replace('-',''))
        while i < len(recs) and recs[i]['date'] <= date:
            r = recs[i]
            by_period[int(r['period'])][int(r['field'])] = (float(r['value']), int(r['date']))
            i += 1
        latest = max(by_period, default=0)
        year, q = divmod(latest, 100)
        use = [(latest,1)] if q==4 else [(latest,1),((year-1)*100+4,1),(latest-100,-1)]
        contributions = [(by_period.get(period, {}).get(field,(math.nan,None)),sign)
                         for period, sign in use for field in ids]
        profit = sum(v*sign for (v,_),sign in contributions)
        disclosures = [d for (_,d),_ in contributions if d is not None]
        # A missing fresh filing must eventually make a stale signal ineligible.
        # Eight months covers the normal September-to-April reporting gap.
        if not latest or pd.Period(f'{year}Q{q}',freq='Q').end_time < pd.Timestamp(sig)-pd.DateOffset(months=8):
            profit = math.nan
        results.append((profit, latest or None, max(disclosures,default=None)))
    return results


def belongs(day, ranges):
    return any(start<=day<=end for start,end in ranges)


def load_actions(path):
    events = defaultdict(list)
    table = pd.read_csv(path)
    if table.duplicated(['SECUCODE','EX_DIVIDEND_DATE','REPORT_DATE']).any():
        raise ValueError('Conflicting duplicate distributions')
    for row in table.itertuples(index=False):
        cash = 0 if pd.isna(row.PRETAX_BONUS_RMB) else row.PRETAX_BONUS_RMB / 10
        bonus = 0 if pd.isna(row.BONUS_IT_RATIO) else row.BONUS_IT_RATIO / 10
        if cash or bonus:
            events[row.SECUCODE].append((row.EX_DIVIDEND_DATE[:10],cash,bonus))
    return events


def summarize_events(events):
    factor, cash = 1., 0.
    for day, d, b in events:
        cash += factor*d
        factor *= 1+b
    return round(factor,12), round(cash,12)


def build(archive, actions, out):
    with archive.open('rb') as f:
        if hashlib.file_digest(f,'sha256').hexdigest()!=SNAPSHOT:
            raise ValueError('Unexpected cn_data.zip SHA-256')
    events = load_actions(actions)
    out.mkdir(parents=True,exist_ok=True)
    with zipfile.ZipFile(archive) as z:
        csi, st = intervals(z,'csi300'), intervals(z,'st')
        bank_intervals = defaultdict(list)
        for line in z.read('cn_data/industry/801780.SI.txt').decode().splitlines():
            bank, first, last = line.split()
            bank_intervals[bank].append((first,last))
        with z.open('cn_data/stock_basic.csv') as f:
            basic = pd.read_csv(f).set_index('ts_code')
        fields = json.loads(z.read('cn_data/financial/fields.json'))['fields']
        ids = [int(k) for k,v in fields.items() if v['name'] in ('profit_dedt','extra_item')]
        assert len(ids)==2
        dates = np.array(z.read('cn_data/calendars/day.txt').decode().splitlines())
        sessions = []
        for m in pd.period_range(START,END,freq='M'):
            idx = np.flatnonzero(np.char.startswith(dates,str(m)))
            sessions.append((int(idx[0])-1,int(idx[0]),int(idx[-1])))
        cutoffs = [str(dates[s]) for s,_,_ in sessions]
        rows, gaps, unmatched = [], [], []
        for symbol,ranges in sorted(csi.items()):
            if not re.fullmatch(r'(?:60\d{4}\.SH|00\d{4}\.SZ)',symbol):
                continue
            if not any(a <= END and b >= cutoffs[0] for a,b in ranges):
                continue
            if f'cn_data/features/{symbol}/open.day.bin' not in z.NameToInfo:
                gaps.append(symbol)
                continue
            f = {k:daily(z,symbol,k,len(dates)) for k in ('open','close','factor','volume','up_limit','down_limit','total_mv')}
            latest_close = pd.Series(f['close']).ffill().to_numpy()
            latest_factor = pd.Series(f['factor']).ffill().to_numpy()
            pit = financials(z,symbol,cutoffs,ids)
            delist = basic.at[symbol,'delist_date']
            ex = sorted(events.get(symbol,[]))
            # Audit dividend/share distributions against the change in the vendor's independent
            # adjustment factor. Material discrepancies can flag placements, rights issues or mergers.
            all_ex = defaultdict(list)
            for e in ex:
                all_ex[e[0]].append(e)
            factor_change = np.abs(latest_factor/np.roll(latest_factor,1)-1) > 1e-5
            announced_ex_date = np.isin(dates,list(all_ex))
            for i in np.flatnonzero(np.isfinite(f['factor']) & (factor_change | announced_ex_date)):
                if not START<=dates[i]<=END: continue
                prev = latest_close[i-1]
                if not np.isfinite(prev): continue
                ratio = latest_factor[i]/latest_factor[i-1]
                mult,cash = summarize_events(all_ex.get(dates[i],[]))
                implied = (prev-cash)/mult
                if abs(prev/ratio-implied) > max(.025, prev*.001):
                    unmatched.append((symbol,dates[i],ratio,prev,implied,prev/ratio))
            for j,(s,a,b) in enumerate(sessions):
                sig, trade, mark = map(str,dates[[s,a,b]])
                if delist==delist and delist <= sig: continue
                can_mark = np.isfinite(latest_close[b])
                actual_open = np.isfinite(f['open'][a]) and f['volume'][a]>0
                open_ref = f['open'][a] if actual_open else latest_close[s]
                # No holding can exist before an IPO.
                if not can_mark or not np.isfinite(open_ref) or open_ref<=0: continue
                profit,period,ann = pit[j]
                cap = f['total_mv'][s]*10000
                member = belongs(sig,ranges)
                eligible = (member and not belongs(sig,st[symbol]) and f['volume'][s]>0
                            and np.isfinite(cap) and cap>0 and np.isfinite(profit) and profit>0)
                ey = profit/cap if eligible else np.nan
                # Includes only close-date stock pool and signal information. Order feasibility
                # is assessed on next month's first market session without replacing lost ranks.
                in_month = [e for e in ex if sig<e[0]<=mark]
                before_factor,before_cash = summarize_events([e for e in in_month if e[0]<=trade])
                after_factor,after_cash = summarize_events([e for e in in_month if e[0]>trade])
                upper,lower = f['up_limit'][a], f['down_limit'][a]
                can_buy = actual_open and np.isfinite(upper) and open_ref < upper-.004
                can_sell = actual_open and np.isfinite(lower) and open_ref > lower+.004
                exit_cash = 0 if pd.notna(delist) and delist<=mark else np.nan
                rows.append(dict(date=trade,signal_date=sig,mark_date=mark,symbol=symbol,asset_type='stock',
                                 earnings_yield=ey,signal_member=int(member),report_period=period,latest_disclosure=ann,
                                 open=round(float(open_ref),2),close=round(float(latest_close[b]),2),
                                 can_buy=int(can_buy),can_sell=int(can_sell),open_share_factor=before_factor,
                                 pre_open_cash=before_cash,end_share_factor=after_factor,post_open_cash=after_cash,
                                 exit_cash=exit_cash))
    frame = pd.DataFrame(rows).sort_values(['date','earnings_yield','symbol'],ascending=[True,False,True])
    frame['rank'] = frame.groupby('date').earnings_yield.rank(method='first',ascending=False).astype('Int64')
    for c in ('latest_disclosure','report_period'):
        frame[c] = frame[c].astype('Int64')
    frame.to_csv(out/'stock_panel.csv.gz',index=False,compression={'method':'gzip','mtime':0},float_format='%.12g')
    audit = frame.groupby('date').agg(tracked=('symbol','size'),members=('signal_member','sum'),eligible=('rank','count'))
    candidates = frame.loc[frame['rank'].le(10),['date','symbol','signal_date']].copy()
    candidates['bank'] = [belongs(day,bank_intervals[s]) for s,day in zip(candidates.symbol,candidates.signal_date)]
    audit['top10_bank_slots'] = candidates.groupby('date').bank.sum()
    audit.to_csv(out/'coverage.csv')
    pd.DataFrame(unmatched,columns=['symbol','date','adj_factor_ratio','previous_close','event_ex_price','vendor_ex_price']).to_csv(out/'action_discrepancies.csv',index=False)
    print(f'{len(frame):,} rows; {frame.symbol.nunique()} codes; {len(audit)} months; {len(unmatched)} action discrepancies; missing quote files {gaps}')
    print(audit.describe().to_string())


if __name__=='__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('archive',type=Path)
    p.add_argument('actions',type=Path)
    p.add_argument('out',type=Path)
    args=p.parse_args()
    build(args.archive,args.actions,args.out)
