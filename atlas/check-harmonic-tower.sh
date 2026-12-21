#!/bin/sh
set -eu
src=atlas/HarmonicTower.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.HarmonicTower." $2 }' "$src"
} | cloud-lean > .build/HarmonicTower.log || { cat .build/HarmonicTower.log; exit 1; }
python3 -B models/axioms.py "$src" .build/HarmonicTower.log
