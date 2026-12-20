#!/bin/sh
set -eu
src=atlas/BandFold.lean
mkdir -p .build
{
  cat atlas/SmoothFold.lean; tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.BandFold." $2 }' "$src"
} | cloud-lean > .build/BandFold.log || { cat .build/BandFold.log; exit 1; }
python3 -B models/axioms.py "$src" .build/BandFold.log
