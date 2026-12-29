"""Check time anchors, rank formation, eligibility, exit records, and the CSI 300 link to v1."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path

import numpy as np
import pandas as pd


def csv_hash(path):
    h = hashlib.sha256()
    with gzip.open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1024 * 1024), b""):
            h.update(chunk)
    return h.hexdigest()


def validate(directory, v1=None, earlier=()):
    path = directory / "panel.csv.gz"
    panel = pd.read_csv(path, low_memory=False)
    assert not panel.duplicated(["d1_date", "symbol"]).any()
    dates = panel[["signal_date", "d1_date", "d2_date", "next_d1_date"]].drop_duplicates().sort_values("d1_date")
    metadata = json.loads((directory/"audit.json").read_text(encoding="utf8"))
    assert len(dates) == metadata["dates"] and dates.next_d1_date.max() == metadata["final_mark"]
    if metadata["final_mark"] == "2026-09-01":
        assert dates.d1_date.str[:7].tolist() == pd.period_range("2025-12","2026-08",freq="M").astype(str).tolist()
    else:
        assert len(dates)==120
    assert (dates.signal_date < dates.d1_date).all() and (dates.d1_date < dates.d2_date).all()
    assert (dates.d2_date < dates.next_d1_date).all()
    assert np.array_equal(dates.next_d1_date.iloc[:-1].to_numpy(), dates.d1_date.iloc[1:].to_numpy())
    pool_ids = [p for p in ("300","500","1000") if "rank"+p in panel]
    for pool in pool_ids:
        rank, member = "rank" + pool, "member" + pool
        subset = panel[panel[rank].notna()].copy()
        assert ((subset[member] == 1) & (subset.signal_status == "eligible")).all()
        assert (subset.latest_disclosure.astype(int).astype(str) <= subset.signal_date.str.replace("-", "")).all()
        # Check ordinal density and monotonicity; the CSV has finite storage precision
        # so equality at the twelfth significant digit is not a definitive raw-score tie.
        for _, values in subset.groupby("d1_date"):
            ordered = values.sort_values(rank)
            assert np.array_equal(ordered[rank], np.arange(1, len(ordered) + 1))
            assert ordered.earnings_yield.is_monotonic_decreasing
    for ep in ("d1", "d2", "next_d1"):
        blocked = panel[ep+"_traded"] == 0
        assert (panel.loc[blocked, ep+"_can_buy"] == 0).all()
        assert (panel.loc[blocked, ep+"_can_sell"] == 0).all()
        assert (panel.loc[~blocked, ep+"_open"] > 0).all()
        assert (panel.loc[panel[ep+"_mark_source"] == "zero_recovery", ep+"_open"] == 0).all()
    # The next D1 mark must be precisely the next row's D1 mark for a continuing ticker.
    nxt = panel[["symbol","d1_date","d1_open","d1_traded"]].rename(columns={"d1_date":"next_d1_date"})
    joined = panel.merge(nxt,on=["symbol","next_d1_date"],suffixes=("","_following"))
    assert np.allclose(joined.next_d1_open,joined.d1_open_following,equal_nan=True)
    assert np.array_equal(joined.next_d1_traded,joined.d1_traded_following)
    # Count distinct terminal securities and preserve the span in which terminal
    # treatment applies. Holdings-specific effects must be checked apart by the engine.
    exits = panel[panel.exit_price.notna()].copy()
    assert (exits.delist_date > exits.signal_date).all() and (exits.delist_date <= exits.next_d1_date).all()
    pools_fields = [stem+p for p in pool_ids for stem in ("member","rank")]
    exits[["symbol","signal_date","d1_date","d2_date","next_d1_date","delist_date","exit_price",
           *pools_fields]].to_csv(directory/"terminal_rows.csv",index=False,lineterminator="\n")
    v1_status = "not supplied"
    if v1:
        original = pd.read_csv(v1).rename(columns={"date":"d1_date"})
        old = original.loc[original["rank"].notna(), ["d1_date","symbol","rank"]]
        new = panel.loc[panel["rank300"].notna(), ["d1_date","symbol","rank300"]]
        common = old.merge(new, on=["d1_date","symbol"], how="outer",indicator=True,validate="one_to_one")
        if not (common._merge.eq("both").all() and np.array_equal(common["rank"],common.rank300)):
            raise ValueError("CSI 300 ranks differ from the parent snapshot")
        v1_status = f"{len(common)} matches across 120 months"
    warmup_counts = {}
    for source in earlier:
        old = pd.read_csv(source, low_memory=False)
        rows = old.loc[old.d1_date.eq(dates.d1_date.min())]
        for pool in pool_ids:
            key = "rank"+pool
            if key not in rows:
                continue
            left = rows.loc[rows[key].notna(), ["symbol",key,"earnings_yield","signal_close"]].sort_values("symbol")
            right = panel.loc[panel.d1_date.eq(dates.d1_date.min()) & panel[key].notna(),
                              ["symbol",key,"earnings_yield","signal_close"]].sort_values("symbol")
            pd.testing.assert_frame_equal(left.reset_index(drop=True),right.reset_index(drop=True),check_exact=True)
            warmup_counts[pool] = len(left)
    return dict(logical_csv_sha256=csv_hash(path), month_anchors=len(dates),
                overlapping_month_endpoint_checks=len(joined), v1_eligible_rank_check=v1_status,
                distinct_terminal_symbols=exits.symbol.nunique(), terminal_stock_month_rows=len(exits),
                **({"warmup_rank_yield_price_matches":warmup_counts} if earlier else {}))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("directory",type=Path)
    p.add_argument("--v1",type=Path)
    p.add_argument("--prior-panels",nargs="*",type=Path,default=[])
    args = p.parse_args()
    report = validate(args.directory,args.v1,args.prior_panels)
    (args.directory/"validation.json").write_text(json.dumps(report,indent=2)+"\n",encoding="utf-8")
    print(json.dumps(report,indent=2))
