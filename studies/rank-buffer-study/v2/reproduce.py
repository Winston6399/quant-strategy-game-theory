"""Recompute the v2 core analyses into one output directory from local research inputs."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path

from v2 import implementation, portfolio, study, transport
from v2.paper.tables import make


ROOT = Path(__file__).resolve().parent
REPO = ROOT.parent
EXPECTED = {
    "panel": "2802ee0dde1cdd79d00f8d85179ed479de0a6dc7b836edc4b7a2a32a25942efb",
    "extension": "7cf18f872396e5c6c23e4c0fc2382d5bca789ac896f366240dfae289d639704d",
    "endpoints": "626c9240a449fe61f68789040acdad3a36b2e2e0315403b88ca4188146ddef65",
}
AGGREGATES = (
    "policy_value.csv", "forecast_scores.csv", "calendar_value.csv", "calibration.csv",
    "execution_counts.csv", "friction_groups.csv", "mechanism_contrasts.csv", "scenario_summary.csv",
    "cash_forecast.csv", "paired_attribution.csv", "size_dispersion.csv", "transport_summary.csv",
    "portfolio_summary.csv", "portfolio_contrasts.csv", "model.json",
)


def sha256(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def run(panel, extension, endpoints, etf_prices, etf_actions, etf_panel, out, reference=None):
    for label, path in (("panel", panel), ("extension", extension), ("endpoints", endpoints)):
        with gzip.open(path, "rb") as stream:
            actual = hashlib.file_digest(stream, "sha256").hexdigest()
        if actual != EXPECTED[label]:
            raise ValueError(f"{label} has an unexpected logical CSV hash: {actual}")
    if reference is not None and reference.resolve() == out.resolve():
        raise ValueError("The reference and output directories must be distinct")
    out.mkdir(parents=True, exist_ok=True)
    study.run(panel, out)
    implementation.summarize(panel, out)
    transport.run_extension(extension, out)
    portfolio.run(panel, endpoints, out/"model.json", etf_prices, etf_actions, etf_panel, out)
    paper = out/"tables"
    paper.mkdir(exist_ok=True)
    make(out, paper)
    report = {"aggregate_sha256":{name:sha256(out/name) for name in AGGREGATES}}
    if reference is not None:
        diffs = [name for name, checksum in report["aggregate_sha256"].items()
                 if not (reference/name).is_file() or sha256(reference/name) != checksum]
        report["reference_differences"] = diffs
    (out/"core_verification.json").write_text(json.dumps(report,indent=2)+"\n",encoding="utf-8")
    if report.get("reference_differences"):
        raise ValueError(f"Reference mismatches: {report['reference_differences']}")
    print(f"Rebuilt {len(AGGREGATES)} core aggregate files and manuscript exhibits in {out}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--panel",type=Path,default=ROOT/"data/generated/panel.csv.gz")
    parser.add_argument("--extension",type=Path,default=ROOT/"data/extension1000/panel.csv.gz")
    parser.add_argument("--endpoints",type=Path,default=ROOT/"data/generated/monthend_marks.csv.gz")
    parser.add_argument("--etf-prices",type=Path,required=True,help="Pinned unadjusted 510300 minute Parquet")
    parser.add_argument("--etf-actions",type=Path,required=True,help="510300 fund distribution history HTML")
    parser.add_argument("--etf-panel",type=Path,default=REPO/"benchmark/local/etf_monthly.csv")
    parser.add_argument("--out",type=Path,default=ROOT/"rebuilt-results")
    parser.add_argument("--reference",type=Path,help="Directory of original aggregates for a byte comparison")
    run(**vars(parser.parse_args()))


if __name__ == "__main__":
    main()
