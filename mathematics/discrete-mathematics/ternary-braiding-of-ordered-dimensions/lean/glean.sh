#!/usr/bin/env bash
# Run after the pinned dependencies are present. Override GLEAN and LEAN with
# the compiler paths on your machine. Build objects in an empty working tree.
set -euo pipefail
cd "$(dirname "$0")"
: "${GLEAN:=glean}" "${LEAN:=lean}" "${LAKE:=lake}"
glean_bin=$(command -v "$GLEAN")
lean_bin=$(command -v "$LEAN")
"$glean_bin" --glean-version
"$lean_bin" --version
deps=$("$LAKE" env printenv LEAN_PATH)
root=$PWD
stage=$(mktemp -d)
trap 'rm -rf "$stage"' EXIT
cp -- *.lean audit.py "$stage/"
paths=$(python3 - "$deps" "$root" <<'PY'
import os,sys
paths=[os.path.abspath(x) for x in sys.argv[1].split(os.pathsep) if x]
print(os.pathsep.join(x for x in paths if x!=os.path.join(sys.argv[2],'.lake','build','lib','lean')))
PY
)
cd "$stage"
export LEAN_PATH=".:$paths"
for name in Walk Walsh Phase Coin Bridge Energy Coherent Rigidity Flux RingWalk Dispersion Trace RingLoss Packet Brunnian UnitWalk PairGate Density Distinguish Decoder Labels PairLocal Reversal HalfCrossing CutMode CliquePlane ReversibleEcho Interaction TwoHeads Exposure IsolatedSign ThreeTails OneReading ModeGap ModeLift TwoLevel QbitState QbitRead Launch Agreement Rays RaysFacts RaysAdjoint RaysJunction RaysCore RaysColumns UniversalRead ThreadTheorem Nominal SourceLaw MarkedShift LoadErrors LoadTransfer LoadBasis LoadBlock Compression StrongLoad Independent Retune SearchCost UnboundedSource; do
    "$glean_bin" -j2 -DwarningAsError=true -o "$name.olean" "$name.lean"
done
LEAN="$lean_bin" python3 audit.py
cp audit.log "$root/glean-audit.log"
