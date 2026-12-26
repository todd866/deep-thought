#!/bin/sh
set -eu
src=atlas/ArrowNoise.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.ArrowNoise." $2 }' "$src"
} | cloud-lean > .build/ArrowNoise.log || { head -45 .build/ArrowNoise.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ArrowNoise.log
