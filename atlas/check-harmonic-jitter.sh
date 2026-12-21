#!/bin/sh
set -eu
src=atlas/HarmonicJitter.lean
mkdir -p .build
{
  cat atlas/HarmonicGrid.lean; tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.HarmonicJitter." $2 }' "$src"
} | cloud-lean > .build/HarmonicJitter.log || { cat .build/HarmonicJitter.log; exit 1; }
python3 -B models/axioms.py "$src" .build/HarmonicJitter.log
