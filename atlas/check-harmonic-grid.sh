#!/bin/sh
set -eu
src=atlas/HarmonicGrid.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.HarmonicGrid." $2 }' "$src"
} | cloud-lean > .build/HarmonicGrid.log || { cat .build/HarmonicGrid.log; exit 1; }
python3 -B models/axioms.py "$src" .build/HarmonicGrid.log
