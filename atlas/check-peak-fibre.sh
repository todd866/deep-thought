#!/bin/sh
set -eu
src=atlas/PeakFibre.lean
mkdir -p .build
{
  cat atlas/PeakMemory.lean
  tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.PeakFibre." $2 }' "$src"
} | cloud-lean > .build/PeakFibre.log || { cat .build/PeakFibre.log; exit 1; }
python3 -B models/axioms.py "$src" .build/PeakFibre.log
