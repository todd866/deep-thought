#!/bin/sh
set -eu
src=atlas/VariationClock.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.VariationClock." $2 }' "$src"
} | cloud-lean > .build/VariationClock.log || { cat .build/VariationClock.log; exit 1; }
python3 -B models/axioms.py "$src" .build/VariationClock.log
