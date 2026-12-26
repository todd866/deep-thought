#!/bin/sh
set -eu
src=atlas/OrderCost.lean
mkdir -p .build
{
  cat atlas/BlindWriter.lean
  tail -n +2 atlas/JitterWidth.lean
  tail -n +2 atlas/BurstPacking.lean
  tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.OrderCost." $2 }' "$src"
} | cloud-lean > .build/OrderCost.log || { cat .build/OrderCost.log; exit 1; }
python3 -B models/axioms.py "$src" .build/OrderCost.log
