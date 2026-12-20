#!/bin/sh
set -eu
src=atlas/LagGrid.lean
mkdir -p .build
{
  cat atlas/LagContrast.lean; tail -n +2 atlas/LagDepth.lean; tail -n +2 atlas/LagBand.lean; tail -n +2 atlas/LagSpectrum.lean; tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.LagGrid." $2 }' "$src"
} | cloud-lean > .build/LagGrid.log || { cat .build/LagGrid.log; exit 1; }
python3 -B models/axioms.py "$src" .build/LagGrid.log
