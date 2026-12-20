#!/bin/sh
set -eu
src=atlas/FiniteReturn.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.FiniteReturn." $2 }' "$src"
} | cloud-lean > .build/FiniteReturn.log || { cat .build/FiniteReturn.log; exit 1; }
python3 -B models/axioms.py "$src" .build/FiniteReturn.log
