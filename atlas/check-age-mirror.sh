#!/bin/sh
set -eu
src=atlas/AgeMirror.lean
mkdir -p .build
{
  cat atlas/PortTour.lean
  sed '/^import /d' atlas/MirrorProgram.lean
  sed '/^import /d' "$src"
  awk '/^theorem / { print "#print axioms DeepThought.AgeMirror." $2 }' "$src"
} | cloud-lean > .build/AgeMirror.log || { cat .build/AgeMirror.log; exit 1; }
python3 -B models/axioms.py "$src" .build/AgeMirror.log
