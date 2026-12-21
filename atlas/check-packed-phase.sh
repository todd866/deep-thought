#!/bin/sh
set -eu
src=atlas/PackedPhase.lean
mkdir -p .build
{
  cat atlas/PhaseClearance.lean
  sed "1d" atlas/FivePhase.lean
  sed "1,2d" atlas/TorusPatch.lean
  sed "1d" atlas/CubeMap.lean
  sed "1,2d" "$src"
  awk '/^theorem / { print "#print axioms DeepThought.PackedPhase." $2 }' "$src"
} | cloud-lean > .build/PackedPhase.log || { cat .build/PackedPhase.log; exit 1; }
python3 -B models/axioms.py "$src" .build/PackedPhase.log
