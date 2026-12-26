#!/bin/sh
set -eu
src=atlas/PhaseCost.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.PhaseCost." $2 }' "$src"
} | cloud-lean > .build/PhaseCost.log || { head -45 .build/PhaseCost.log; exit 1; }
python3 -B models/axioms.py "$src" .build/PhaseCost.log
