"""Independent 2026 cohort extension plus the single warm-up ranking month."""
import argparse
from pathlib import Path

from v2.data.build import run


TIME_ACTION_HASH = "21c309b29f256fa5e67ec2c1e7280f2f48d02132044251313efaa156560066d2"


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("archive","distributions","actions2026","destination"):
        p.add_argument(name,type=Path)
    args=p.parse_args()
    run(args.archive,args.distributions,args.actions2026,args.destination,pool_ids=("300","500","1000"),
        start="2025-12",end="2026-08",terminal="2026-09-01",tail_hash=TIME_ACTION_HASH)
