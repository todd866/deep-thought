#!/bin/sh
set -eu
src=atlas/ArrowPeak.lean
mkdir -p .build
{
  cat atlas/ArrowNoise.lean
  tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.ArrowPeak." $2 }' "$src"
} | cloud-lean > .build/ArrowPeak.log || { head -45 .build/ArrowPeak.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ArrowPeak.log
