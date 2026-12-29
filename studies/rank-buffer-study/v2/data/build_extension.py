"""Compile the separately locked CSI 1000 extension with the common data rules."""
import argparse
from pathlib import Path

from v2.data.build import run


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for name in ("archive", "distributions", "tail", "destination"):
        p.add_argument(name,type=Path)
    args = p.parse_args()
    run(args.archive, args.distributions, args.tail, args.destination, pool_ids=("1000",))
