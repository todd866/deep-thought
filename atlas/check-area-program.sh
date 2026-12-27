#!/bin/sh
set -eu
src=atlas/AreaProgram.lean
mkdir -p .build
{
  cat atlas/AreaPlanes.lean
  sed '/^import /d' atlas/AreaReset.lean
  sed '/^import /d' "$src"
  awk '/^theorem / { print "#print axioms DeepThought.AreaProgram." $2 }' "$src"
} | cloud-lean > .build/AreaProgram.log || { cat .build/AreaProgram.log; exit 1; }
python3 -B models/axioms.py "$src" .build/AreaProgram.log
