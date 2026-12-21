#!/bin/sh
set -eu
src=atlas/PairProgram.lean
mkdir -p .build
{
  cat atlas/PortTour.lean
  sed '/^import /d' atlas/MirrorProgram.lean
  sed '/^import /d' atlas/AgeMirror.lean
  sed '/^import /d' atlas/PortPairs.lean
  sed '/^import /d' "$src"
  awk '/^theorem / { print "#print axioms DeepThought.PairProgram." $2 }' "$src"
} | cloud-lean > .build/PairProgram.log || { cat .build/PairProgram.log; exit 1; }
python3 -B models/axioms.py "$src" .build/PairProgram.log
