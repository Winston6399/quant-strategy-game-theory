"""Collect the final entitlement window, after the 2016–25 parent snapshot ends."""
import argparse
import csv
import json
from pathlib import Path
from urllib.parse import urlencode
from urllib.request import Request, urlopen

from data_pipeline.fetch_actions import API, FIELDS


def fetch(path, start="2026-01-01", through="2026-01-05"):
    query = dict(reportName="RPT_SHAREBONUS_DET", columns=FIELDS, pageSize=500,
                 pageNumber=1, sortColumns="EX_DIVIDEND_DATE,SECUCODE,REPORT_DATE",
                 sortTypes="1,1,1", filter=f"(EX_DIVIDEND_DATE>='{start}')(EX_DIVIDEND_DATE<='{through}')")
    rows = []
    page = 1
    while True:
        query["pageNumber"] = page
        request = Request(API + "?" + urlencode(query), headers={"User-Agent":"Mozilla/5.0 (academic replication)"})
        with urlopen(request, timeout=45) as f:
            answer = json.load(f)
        if not answer.get("success"):
            raise ValueError(f"Unexpected public data response: {answer}")
        part = answer["result"]
        rows.extend(part["data"])
        if page == part["pages"]:
            break
        page += 1
    if len(rows) != part["count"] or len(rows) != len({(r["SECUCODE"],r["REPORT_DATE"],r["EX_DIVIDEND_DATE"]) for r in rows}):
        raise ValueError("Incomplete or duplicate terminal dividend table")
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("w", newline="", encoding="utf-8") as f:
        writer = csv.DictWriter(f, fieldnames=FIELDS.split(","), lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)
    print(f"{len(rows)} distribution records for the terminal window")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--through", choices=("2026-01-05","2026-09-01"),default="2026-01-05")
    args=parser.parse_args()
    fetch(args.output,through=args.through)
