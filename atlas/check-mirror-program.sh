#!/bin/sh
set -eu
src=atlas/MirrorProgram.lean
mkdir -p .build
{
  cat atlas/PortTour.lean
  sed '/^import /d' "$src"
  awk '/^theorem / { print "#print axioms DeepThought.MirrorProgram." $2 }' "$src"
} | cloud-lean > .build/MirrorProgram.log || { cat .build/MirrorProgram.log; exit 1; }
python3 -B models/axioms.py "$src" .build/MirrorProgram.log
