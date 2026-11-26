"""Fetch the Eastmoney implemented-distribution table by ex-date and freeze the result."""
import argparse
import csv
import json
import time
from pathlib import Path
from urllib.parse import urlencode
from urllib.request import Request, urlopen

FIELDS = 'SECUCODE,EX_DIVIDEND_DATE,EQUITY_RECORD_DATE,PRETAX_BONUS_RMB,BONUS_IT_RATIO,REPORT_DATE,ASSIGN_PROGRESS'
API = 'https://datacenter-web.eastmoney.com/api/data/v1/get'


def fetch(page, year):
    params = dict(reportName='RPT_SHAREBONUS_DET', columns=FIELDS, pageSize=500, pageNumber=page,
                  sortColumns='EX_DIVIDEND_DATE,SECUCODE,REPORT_DATE', sortTypes='1,1,1',
                  filter=f"(EX_DIVIDEND_DATE>='{year}-01-01')(EX_DIVIDEND_DATE<='{year}-12-31')")
    req = Request(API + '?' + urlencode(params), headers={'User-Agent': 'Mozilla/5.0 (academic replication)'})
    for attempt in range(4):
        try:
            with urlopen(req, timeout=30) as f:
                answer = json.load(f)
            if not answer['success']:
                raise ValueError(str(answer))
            return answer['result']
        except (OSError, ValueError):
            if attempt == 3:
                raise
            time.sleep(1 + attempt)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('out', type=Path)
    args = p.parse_args()
    records = []
    for year in range(2016, 2026):
        result = fetch(1, year)
        rows = result['data']
        for page in range(2, result['pages'] + 1):
            rows.extend(fetch(page, year)['data'])
        if len(rows) != result['count']:
            raise ValueError(f'Incomplete year {year}')
        records.extend(rows)
        print(year, len(rows), flush=True)
    args.out.parent.mkdir(parents=True, exist_ok=True)
    with args.out.open('w', encoding='utf-8', newline='') as f:
        writer = csv.DictWriter(f, fieldnames=FIELDS.split(','), lineterminator='\n')
        writer.writeheader()
        writer.writerows(records)


if __name__ == '__main__':
    main()
