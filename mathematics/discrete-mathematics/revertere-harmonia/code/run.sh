#!/bin/sh
# run.sh [GLEAN]: the figure through glean. the law is checked and printed with its way back, built three ways
# (-O3, -O0, and with every number the theorem asks for looked at), run out and back, and the world gives its seal.
set -e
GLEAN="${1:-glean}"
CC="${CC:-cc}"
D="$(cd "$(dirname "$0")" && pwd)"
O="$D/.build"
mkdir -p "$O"
"$GLEAN" --law "$D/one.lean" > "$O/one.inc"
for b in "o3:-O3" "o0:-O0" "true:-O2 -DGLEAN_TRUE"; do
  n="${b%%:*}"
  $CC ${b#*:} -std=c11 -Wall -Wextra -Werror -I "$O" "$D/one.c" -o "$O/one-$n" -lm
  "$O/one-$n"
done
"$GLEAN" --seal "$D/one.lean"
