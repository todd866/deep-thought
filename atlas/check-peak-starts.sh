#!/bin/sh
set -eu
src=atlas/PeakStarts.lean
mkdir -p .build
{
  cat atlas/PeakMemory.lean
  tail -n +2 atlas/PeakCapacity.lean
  tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.PeakStarts." $2 }' "$src"
} | cloud-lean > .build/PeakStarts.log || { cat .build/PeakStarts.log; exit 1; }
python3 -B models/axioms.py "$src" .build/PeakStarts.log
