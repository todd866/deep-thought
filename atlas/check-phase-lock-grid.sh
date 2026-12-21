#!/bin/sh
set -eu
src=atlas/PhaseLockGrid.lean
mkdir -p .build
{
  cat atlas/HarmonicGrid.lean; tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.PhaseLockGrid." $2 }' "$src"
} | cloud-lean > .build/PhaseLockGrid.log || { cat .build/PhaseLockGrid.log; exit 1; }
python3 -B models/axioms.py "$src" .build/PhaseLockGrid.log
