#!/bin/sh
set -eu
src=atlas/PortPairs.lean
mkdir -p .build
{
  cat atlas/PortTour.lean
  sed '/^import /d' atlas/MirrorProgram.lean
  sed '/^import /d' atlas/AgeMirror.lean
  sed '/^import /d' "$src"
  awk '/^theorem / { print "#print axioms DeepThought.PortPairs." $2 }' "$src"
} | cloud-lean > .build/PortPairs.log || { cat .build/PortPairs.log; exit 1; }
python3 -B models/axioms.py "$src" .build/PortPairs.log
