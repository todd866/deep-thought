#!/bin/sh
set -eu
src=atlas/PairCorrection.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.PairCorrection." $2 }' "$src"
} | cloud-lean > .build/PairCorrection.log || { cat .build/PairCorrection.log; exit 1; }
python3 -B models/axioms.py "$src" .build/PairCorrection.log
