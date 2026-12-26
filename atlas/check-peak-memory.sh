#!/bin/sh
set -eu
src=atlas/PeakMemory.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.PeakMemory." $2 }' "$src"
} | cloud-lean > .build/PeakMemory.log || { cat .build/PeakMemory.log; exit 1; }
python3 -B models/axioms.py "$src" .build/PeakMemory.log
