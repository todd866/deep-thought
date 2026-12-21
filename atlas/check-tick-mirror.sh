#!/bin/sh
set -eu
src=atlas/TickMirror.lean
mkdir -p .build
{
  cat atlas/PortTour.lean
  sed '/^import /d' atlas/MirrorProgram.lean
  sed '/^import /d' "$src"
  awk '/^theorem / { print "#print axioms DeepThought.TickMirror." $2 }' "$src"
} | cloud-lean > .build/TickMirror.log || { cat .build/TickMirror.log; exit 1; }
python3 -B models/axioms.py "$src" .build/TickMirror.log
