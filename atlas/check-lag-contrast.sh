#!/bin/sh
set -eu
src=atlas/LagContrast.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.LagContrast." $2 }' "$src"
} | cloud-lean > .build/LagContrast.log || { cat .build/LagContrast.log; exit 1; }
python3 -B models/axioms.py "$src" .build/LagContrast.log
