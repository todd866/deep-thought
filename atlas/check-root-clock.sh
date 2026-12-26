#!/bin/sh
set -eu
src=atlas/RootClock.lean
mkdir -p .build
{
  cat atlas/BlindWriter.lean
  tail -n +2 atlas/JitterWidth.lean
  tail -n +2 atlas/BurstPacking.lean
  tail -n +2 atlas/OrderCost.lean
  tail -n +2 atlas/OverlapClock.lean
  tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.RootClock." $2 }' "$src"
} | cloud-lean > .build/RootClock.log || { cat .build/RootClock.log; exit 1; }
python3 -B models/axioms.py "$src" .build/RootClock.log
