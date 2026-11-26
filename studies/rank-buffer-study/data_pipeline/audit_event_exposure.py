"""Cross-check actual held security-dates against corporate action discrepancy flags."""
import argparse
from collections import defaultdict
import csv
import gzip
from pathlib import Path

from engine import Panel, prepare_panel, run_backtest


def audit(panel_path, gaps_path):
    with gzip.open(panel_path,'rt',encoding='utf-8') as f:
        months = prepare_panel(csv.DictReader(f)).by_type['stock']
    with open(gaps_path,encoding='utf-8') as f:
        gaps = list(csv.DictReader(f))
    hits, exits = set(),set()
    blocks = [months[:60],months[60:]]+[months[i:i+12] for i in range(60,120,12)]
    for block in blocks:
        for k in (10,15,20,30,40):
            for capital in (20000,100000,500000):
                result = run_backtest(Panel({'stock':block}),capital,k)
                transactions,terminal = defaultdict(list), defaultdict(list)
                for t in result['trades']:
                    transactions[t['date']].append(t)
                for a in result['actions']:
                    terminal[a['date']].append(a['symbol'])
                    exits.add((a['date'],a['symbol']))
                held = set()
                for m in block:
                    before = held.copy()
                    for t in transactions[m.day]:
                        if t['side']=='buy': held.add(t['symbol'])
                        else: held.remove(t['symbol'])
                    for g in gaps:
                        if g['date'][:7] != m.day[:7]: continue
                        owners = before if g['date']==m.day else held
                        if g['symbol'] in owners:
                            hits.add((g['symbol'],g['date']))
                    held.difference_update(terminal[m.day])
    return sorted(hits),sorted(exits)


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('panel',type=Path)
    p.add_argument('discrepancies',type=Path)
    args=p.parse_args()
    hits,exits=audit(args.panel,args.discrepancies)
    print('Held security-dates with factor discrepancies:',hits)
    print('Terminal liquidations while held:',exits)
