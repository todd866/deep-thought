#!/bin/sh
set -eu
src=atlas/LagBand.lean
mkdir -p .build
{
  cat atlas/LagContrast.lean; tail -n +2 atlas/LagDepth.lean; tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.LagBand." $2 }' "$src"
} | cloud-lean > .build/LagBand.log || { cat .build/LagBand.log; exit 1; }
python3 -B models/axioms.py "$src" .build/LagBand.log
