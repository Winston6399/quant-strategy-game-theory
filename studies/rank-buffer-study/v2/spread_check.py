"""Post-design execution sensitivity with the Abdi–Ranaldo two-day corrected CHL estimator."""
import argparse
import csv
import gzip
import hashlib
import json
from dataclasses import replace
from pathlib import Path
from zipfile import ZipFile

import numpy as np
import pandas as pd

from data_pipeline.build_stock_panel import SNAPSHOT, daily
from v2.engine import BASE, evaluate_switch, prepare_security
from v2.study import blocks, calendar_series, cut_scores, estimate


TIERS = {20000: 3., 100000: 2.5, 500000: 1.5}


def daily_chl(high, low, close, volume, factor):
    """Return the two-day corrected spread, indexed by the *later* trading date."""
    valid = (np.isfinite(high) & np.isfinite(low) & np.isfinite(close) & np.isfinite(factor)
             & (factor > 0) & (low > 0) & (low < high) & (close >= low-1e-5)
             & (close <= high+1e-5) & (volume > 0))
    log_mid = np.full(len(close),np.nan)
    log_close = log_mid.copy()
    log_mid[valid] = 0.5*(np.log(high[valid])+np.log(low[valid])) + np.log(factor[valid])
    log_close[valid] = np.log(close[valid])+np.log(factor[valid])
    # Retain the preceding usable prices on zero-range and nontrading dates.
    mid = pd.Series(log_mid).ffill().to_numpy()
    c = pd.Series(log_close).ffill().to_numpy()
    s = np.full(len(c),np.nan)
    s[1:] = 20000*np.sqrt(np.maximum((c[:-1]-mid[:-1])*(c[:-1]-mid[1:]),0))
    return s,valid


def read_chl(archive, needs):
    with archive.open("rb") as f:
        if hashlib.file_digest(f,"sha256").hexdigest()!=SNAPSHOT:
            raise ValueError("Stock price archive differs from the pinned snapshot")
    prices=[]
    with ZipFile(archive) as z:
        dates=np.array(z.read("cn_data/calendars/day.txt").decode().splitlines())
        months=np.array([d[:7] for d in dates])
        for symbol,sigdates in sorted(needs.items()):
            inputs=[daily(z,symbol,f,len(dates)).astype(float) for f in ("high","low","close","volume","factor")]
            values,valid=daily_chl(*inputs)
            for sig in sorted(sigdates):
                idx=np.flatnonzero((months==sig[:7]) & (dates<=sig))
                if not len(idx) or dates[idx[-1]]!=sig:
                    raise ValueError("Signal date absent from the trading calendar")
                # Both ends of each price pair must be within the lagged calendar month.
                window=values[idx[1:]]
                applicable=int(np.isfinite(window).sum())
                genuine=int(valid[idx].sum())
                bp=float(np.nanmean(window)) if min(applicable,genuine)>=12 else None
                prices.append(dict(signal_date=sig,symbol=symbol,last_price_date=str(dates[idx[-1]]),
                                   usable_hlc_sessions=genuine,finite_within_month_pairs=applicable,chl_full_bp=bp))
    return pd.DataFrame(prices)


def summarize(frame, model):
    draws=blocks(6)
    policies,scales=[],[]
    for scen,group in frame.groupby("scenario"):
        for cap,f in group.groupby("capital"):
            for reference in ("hold","switch"):
                vals=calendar_series(f,"gain_vs_"+reference)
                point,lo,hi=estimate(vals,draws)
                policies.append(dict(scenario=scen,capital=cap,reference=reference,events=len(f),
                                     represented_months=f.date.nunique(),observed_spread_pairs=f.proxy_complete.sum(),
                                     buy_fills=f.buy_filled.sum(),mean_sell_bp=f.sell_spread_bp.mean(),
                                     mean_buy_bp=f.buy_spread_bp.mean(),point_bp=point,low_bp=lo,high_bp=hi))
        small=group.loc[group.capital.eq(20000),["date","pair","new_lot_share","hold_advantage_bp"]]
        large=group.loc[group.capital.eq(500000),["date","pair","hold_advantage_bp"]]
        joined=small.merge(large,on=["date","pair"],suffixes=("_small","_large"),validate="one_to_one")
        if len(joined)!=len(small):
            raise ValueError("Lost an event on common size support")
        joined["difference"]=joined.hold_advantage_bp_small-joined.hold_advantage_bp_large
        joined["bucket"]=cut_scores(joined.new_lot_share,model["training_lot_share_tercile_boundaries"])
        full=calendar_series(joined,"difference")
        point,lo,hi=estimate(full,draws)
        scales.append(dict(scenario=scen,effect="small_minus_large_all_60_dates",events=len(joined),
                           point_bp=point,low_bp=lo,high_bp=hi))
        high=calendar_series(joined[joined.bucket.eq("high")],"difference",np.nan)
        low=calendar_series(joined[joined.bucket.eq("low")],"difference",np.nan)
        replicates=np.nanmean(high[draws],axis=1)-np.nanmean(low[draws],axis=1)
        lo,hi=np.nanquantile(replicates,[.025,.975])
        scales.append(dict(scenario=scen,effect="high_minus_low_small_large_spread",
                           events=joined.bucket.isin(["high","low"]).sum(),
                           point_bp=np.nanmean(high)-np.nanmean(low),low_bp=lo,high_bp=hi))
    return pd.DataFrame(policies),pd.DataFrame(scales)


def run(archive,panel,out):
    forecasts=pd.read_csv(out/"forecast_events.csv",dtype={"pool":str})
    forecasts=forecasts.loc[forecasts.pool.eq("500")].copy()
    model=json.loads((out/"model.json").read_text(encoding="utf-8"))
    needs={}
    for f in forecasts.itertuples():
        for s in (f.old,f.new):
            needs.setdefault(s,set()).add(f.signal_date)
    table=read_chl(archive,needs)
    proxy={(f.signal_date,f.symbol):f.chl_full_bp for f in table.itertuples()}
    bars={}
    with gzip.open(panel,"rt",encoding="utf-8-sig",newline="") as stream:
        for r in csv.DictReader(stream):
            key=(r["signal_date"],r["symbol"])
            if key in proxy:
                bars[key]=prepare_security(r)
    rows=[]
    for f in forecasts.itertuples():
        old=(f.signal_date,f.old)
        new=(f.signal_date,f.new)
        for market,tiers in ((False,False),(True,False),(False,True),(True,True)):
            commission=TIERS[f.capital] if tiers else BASE.commission_bp
            def leg(key):
                spread=proxy[key] if market and np.isfinite(proxy[key]) else BASE.full_spread_bp
                return replace(BASE,full_spread_bp=spread,commission_bp=commission)
            a,b=leg(old),leg(new)
            outcome=evaluate_switch(bars[old],bars[new],f.capital,a,buy_scenario=b)
            y=outcome["hold_advantage_bp"]
            if not market and not tiers and abs(y-f.hold_advantage_bp)>1e-7:
                raise ValueError("Baseline ledger differs from fixed forecast input")
            label=("chl" if market else "fixed10")+("_tiered" if tiers else "_uniform")
            rows.append(dict(date=f.date,pair=f.pair,capital=f.capital,scenario=label,new_lot_share=f.new_lot_share,
                             forecast_bp=f.forecast_bp,hold=f.hold,proxy_complete=np.isfinite(proxy[old]) and np.isfinite(proxy[new]),
                             sell_spread_bp=a.full_spread_bp,buy_spread_bp=b.full_spread_bp,commission_bp=commission,
                             buy_filled=outcome["buy_filled"],status=outcome["status"],execution_cost=outcome["execution_cost"],
                             hold_advantage_bp=y,gain_vs_hold=0. if f.hold else -y,gain_vs_switch=y if f.hold else 0.))
    frame=pd.DataFrame(rows)
    policies,scale=summarize(frame,model)
    for name,data in (("quotes",table),("event_results",frame),("policies",policies),("scale",scale)):
        data.to_csv(out/f"spread_{name}.csv",index=False)


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive",type=Path,required=True)
    parser.add_argument("--panel",type=Path,default=Path("v2/data/generated/panel.csv.gz"))
    parser.add_argument("--out",type=Path,default=Path("v2/results"))
    run(**vars(parser.parse_args()))
