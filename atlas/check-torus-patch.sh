#!/bin/sh
set -eu
src=atlas/TorusPatch.lean
mkdir -p .build
{
  cat atlas/PhaseClearance.lean
  sed "1d" atlas/FivePhase.lean
  sed "1,2d" "$src"
  awk '/^theorem / { print "#print axioms DeepThought.TorusPatch." $2 }' "$src"
} | cloud-lean > .build/TorusPatch.log || { cat .build/TorusPatch.log; exit 1; }
python3 -B models/axioms.py "$src" .build/TorusPatch.log
