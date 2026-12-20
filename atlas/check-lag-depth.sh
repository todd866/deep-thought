#!/bin/sh
set -eu
src=atlas/LagDepth.lean
mkdir -p .build
{
  cat atlas/LagContrast.lean; tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.LagDepth." $2 }' "$src"
} | cloud-lean > .build/LagDepth.log || { cat .build/LagDepth.log; exit 1; }
python3 -B models/axioms.py "$src" .build/LagDepth.log
