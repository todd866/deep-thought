#!/bin/sh
set -eu
src=atlas/LagWidth.lean
mkdir -p .build
{
  cat atlas/LagContrast.lean; tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.LagWidth." $2 }' "$src"
} | cloud-lean > .build/LagWidth.log || { cat .build/LagWidth.log; exit 1; }
python3 -B models/axioms.py "$src" .build/LagWidth.log
