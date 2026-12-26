#!/bin/sh
set -eu
src=atlas/BurstPacking.lean
mkdir -p .build
{
  cat atlas/BlindWriter.lean
  tail -n +2 atlas/JitterWidth.lean
  tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.BurstPacking." $2 }' "$src"
} | cloud-lean > .build/BurstPacking.log || { cat .build/BurstPacking.log; exit 1; }
python3 -B models/axioms.py "$src" .build/BurstPacking.log
