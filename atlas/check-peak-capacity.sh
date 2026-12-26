#!/bin/sh
set -eu
src=atlas/PeakCapacity.lean
mkdir -p .build
{
  cat atlas/PeakMemory.lean
  tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.PeakCapacity." $2 }' "$src"
} | cloud-lean > .build/PeakCapacity.log || { cat .build/PeakCapacity.log; exit 1; }
python3 -B models/axioms.py "$src" .build/PeakCapacity.log
