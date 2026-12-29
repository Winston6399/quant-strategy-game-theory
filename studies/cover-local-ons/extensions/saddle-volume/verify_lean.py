"""Audit the public theorems after running lake build (Python standard library)."""
import re
import subprocess
import tempfile
from pathlib import Path


def main():
    root = Path(__file__).resolve().parent
    sources = sorted(root.glob("*.lean"))
    commands = [f"import {source.stem}" for source in sources]
    names = set()
    for source in sources:
        namespace = None
        for line in source.read_text(encoding="utf-8").splitlines():
            if match := re.fullmatch(r"namespace (\w+)", line):
                namespace = match[1]
            if match := re.match(r"^theorem (\S+)", line):
                name = f"{namespace}.{match[1]}"
                if name in names:
                    raise SystemExit(f"Duplicate declaration in audit input: {name}")
                names.add(name)
                commands.append(f"#print axioms {name}")
    with tempfile.TemporaryDirectory() as tmp:
        script = Path(tmp) / "Audit.lean"
        script.write_text("\n".join(commands) + "\n", encoding="utf-8")
        proc = subprocess.run(["lake", "env", "lean", str(script)], cwd=root,
                              capture_output=True, encoding="utf-8")
    if proc.returncode:
        raise SystemExit(proc.stderr + proc.stdout)
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    seen = set()
    for line in proc.stdout.splitlines():
        if match := re.fullmatch(r"'([^']+)' depends on axioms: \[([^]]*)\]", line):
            name, axioms = match.groups()
            extra = set(axioms.split(", ")) - allowed if axioms else set()
            if extra:
                raise SystemExit(f"{name} uses additional axioms: {sorted(extra)}")
            seen.add(name)
        elif match := re.fullmatch(r"'([^']+)' does not depend on any axioms", line):
            seen.add(match[1])
    if seen != names:
        raise SystemExit(f"Declaration mismatch: {sorted(seen ^ names)}")
    print(f"{len(names)} public theorems checked across {len(sources)} Lean modules.")


if __name__ == "__main__":
    main()
