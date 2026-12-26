#!/bin/sh
set -eu
src=atlas/FlowClock.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.FlowClock." $2 }' "$src"
} | cloud-lean > .build/FlowClock.log || { cat .build/FlowClock.log; exit 1; }
python3 -B models/axioms.py "$src" .build/FlowClock.log
