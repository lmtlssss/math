#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
cc -Wall -Wextra -Werror -std=c11 -O2 qbit_run.c qbit.c -o "$out/register"
"$out/register" > "$out/results.txt"
cmp "$out/results.txt" qbit-results.txt
echo "qbit phase reversal and restoration reproduced at all nine sizes."
export OPENBLAS_NUM_THREADS=1
python3 experiment.py
python3 - <<'PY'
from pathlib import Path
import math
def table(path):
    return [[float(z) for z in line.split()] for line in Path(path).read_text().splitlines() if line.strip() and line.strip()[0].isdecimal()]
rows=table("observations.txt")
ref=table("observations-reference.txt")
if len(rows)!=33 or len(ref)!=len(rows): raise SystemExit("Incomplete set of observations")
for a,b in zip(rows,ref):
    if len(a)!=len(b) or not all(math.isclose(x,y,abs_tol=1e-9,rel_tol=1e-9) for x,y in zip(a,b)):
        raise SystemExit(f"Difference in numerical replay: {a} vs {b}")
print("Compared seven crossings, twenty full-register returns and six load cases.")
PY
mv entrances.pdf loads.pdf ../figures/
