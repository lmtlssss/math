"""Check the dependency report from Lean's #print axioms."""
from pathlib import Path
import re
names = [s.split()[-1] for s in Path("Audit.lean").read_text().splitlines()
         if s.startswith("#print axioms ")]
allowed = {"propext", "Classical.choice", "Quot.sound"}
seen, deps = [], set()
for line in Path("audit.log").read_text().splitlines():
    m = re.fullmatch(r"'(.+)' (?:depends on axioms: \[([^]]+)\]|does not depend on any axioms)", line.strip())
    if not m:
        raise SystemExit("Unexpected Lean output " + line)
    seen.append(m[1])
    if m[2]:
        deps.update(m[2].split(", "))
if seen != names or len(seen) != len(set(seen)) or deps - allowed:
    raise SystemExit("Review required for theorem list or dependencies " + repr(deps))
print(f"{len(seen)} distinct public declarations checked")
print("Axioms used across the list", ", ".join(sorted(deps)))
