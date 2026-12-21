#!/bin/sh
set -eu
src=atlas/HarmonicOrder.lean
mkdir -p .build
{
  cat atlas/HarmonicGrid.lean; tail -n +2 atlas/PhaseLockGrid.lean; tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.HarmonicOrder." $2 }' "$src"
} | cloud-lean > .build/HarmonicOrder.log || { cat .build/HarmonicOrder.log; exit 1; }
python3 -B models/axioms.py "$src" .build/HarmonicOrder.log
