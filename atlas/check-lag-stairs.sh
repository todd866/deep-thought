#!/bin/sh
set -eu
src=atlas/LagStairs.lean
mkdir -p .build
{
  cat atlas/LagContrast.lean; tail -n +2 atlas/LagDepth.lean; tail -n +2 atlas/LagBand.lean; tail -n +2 atlas/LagSpectrum.lean; tail -n +2 atlas/LagGrid.lean; tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.LagStairs." $2 }' "$src"
} | cloud-lean > .build/LagStairs.log || { cat .build/LagStairs.log; exit 1; }
python3 -B models/axioms.py "$src" .build/LagStairs.log
