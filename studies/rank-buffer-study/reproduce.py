"""Rebuild original inputs, run all analyses and regenerate the manuscript exhibits."""
import argparse
import csv
import gzip
import hashlib
import json
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
SOURCE = ("https://huggingface.co/datasets/joshuaxql/qlib_data/resolve/"
          "ee0fa6b2299cb5e927d2df491888c84f6c9c027a/cn_data.zip")


def call(*args):
    subprocess.run([sys.executable, "-B", *map(str, args)], cwd=ROOT, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, default=ROOT / "cache/cn_data.zip")
    parser.add_argument("--actions", type=Path, default=ROOT / "cache/actions.csv")
    parser.add_argument("--existing-panels", action="store_true",
                        help="Reuse the two generated panels, retaining archive for sector attribution.")
    args = parser.parse_args()
    archive, actions = args.archive.resolve(), args.actions.resolve()
    if not archive.exists():
        archive.parent.mkdir(exist_ok=True, parents=True)
        partial = archive.with_suffix(".partial")
        subprocess.run(["curl", "-fL", "--retry", "3", "-o", str(partial), SOURCE], check=True)
        with partial.open("rb") as stream:
            if hashlib.file_digest(stream, "sha256").hexdigest() != "50d6fbb35634eb858f0e665e4811cbcbdcaccfba1d1e0084e8b7227deae17757":
                raise ValueError("Stock snapshot hash mismatch")
        partial.replace(archive)
    stock = Path("data_pipeline/generated/stock_panel.csv.gz")
    etf = Path("benchmark/local/etf_monthly.csv")
    if not args.existing_panels:
        if not actions.exists():
            call("data_pipeline/fetch_actions.py", actions)
        call("data_pipeline/build_stock_panel.py", archive, actions, stock.parent)
        call("benchmark/fetch_etf.py")
    call("-m", "unittest", "discover", "-v")
    call("-m", "unittest", "discover", "-s", "data_pipeline", "-v")
    call("-m", "data_pipeline.audit_event_exposure", stock, stock.parent / "action_discrepancies.csv")
    call("-m", "research.mechanism")
    call("analyze.py", stock, etf)
    call("-m", "research.robustness", stock, etf)
    call("-m", "research.actual_pairs")
    call("-m", "research.exposures", archive)
    call("-m", "research.paper_tables")
    expected = json.loads((ROOT / "reference_hashes.json").read_text(encoding="utf8"))
    observed = json.loads((ROOT / "results/run.json").read_text(encoding="utf8"))["sha256"]
    with gzip.open(ROOT / stock, "rb") as stream:
        observed["stock_csv_lf"] = hashlib.sha256(stream.read().replace(b"\r\n", b"\n")).hexdigest()
    for name in ("stock_csv_lf", "etf_monthly.csv"):
        digest = expected[name]
        if observed.get(name) != digest:
            raise ValueError(f"Observed panel hash differs from the original experiment: {name}. "
                             "See provider versions, revisions and software versions.")
    with (ROOT / "results/performance.csv").open(encoding="utf8") as stream:
        if len(list(csv.DictReader(stream))) != 180:
            raise ValueError("Expected 2 splits × 5 scenarios × 3 capital levels × 6 policies.")
    print("Reproduced both input hashes and all 180 strategy summaries.")


if __name__ == "__main__":
    main()
