#!/usr/bin/env bash
# check.sh: every proof rebuilt, and the axioms each theorem rests on compared with the report that is kept
set -euo pipefail
cd "$(dirname "$0")/.."
lean_cmd=${LEAN:-lean}
"$lean_cmd" --version
python3 verification/verify.py --lean "$lean_cmd" --check
