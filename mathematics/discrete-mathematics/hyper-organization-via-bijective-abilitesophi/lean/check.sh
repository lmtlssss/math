#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

lake_cmd=${LAKE:-lake}
lean_cmd=${LEAN:-lean}
"$lake_cmd" env "$lean_cmd" --version

# Fetch only the mathlib modules used by these sources, plus their imports.
# A locally built dependency tree works without the download step.
modules=()
missing=0
while IFS= read -r name; do
  modules+=("$name")
  [[ -f ".lake/packages/mathlib/.lake/build/lib/lean/${name//.//}.olean" ]] || missing=1
done < <(awk '$1 == "import" && $2 ~ /^Mathlib\./ {print $2}' ./*.lean | LC_ALL=C sort -u)

if [[ $missing == 1 ]]; then
  "$lake_cmd" exe cache get "${modules[@]}"
fi

"$lake_cmd" build
if ! "$lake_cmd" env "$lean_cmd" -DwarningAsError=true Audit.lean > audit.log; then
  cat audit.log >&2
  exit 1
fi
python3 audit.py
