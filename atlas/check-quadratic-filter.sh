#!/bin/sh
set -eu
src=atlas/QuadraticFilter.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.QuadraticFilter." $2 }' "$src"
} | cloud-lean > .build/QuadraticFilter.log || { cat .build/QuadraticFilter.log; exit 1; }
python3 -B models/axioms.py "$src" .build/QuadraticFilter.log
