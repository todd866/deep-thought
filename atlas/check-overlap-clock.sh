#!/bin/sh
set -eu
src=atlas/OverlapClock.lean
mkdir -p .build
{
  cat atlas/BlindWriter.lean
  tail -n +2 atlas/JitterWidth.lean
  tail -n +2 atlas/BurstPacking.lean
  tail -n +2 atlas/OrderCost.lean
  tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.OverlapClock." $2 }' "$src"
} | cloud-lean > .build/OverlapClock.log || { cat .build/OverlapClock.log; exit 1; }
python3 -B models/axioms.py "$src" .build/OverlapClock.log
