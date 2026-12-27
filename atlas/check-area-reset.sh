#!/bin/sh
set -eu
src=atlas/AreaReset.lean
mkdir -p .build
{
  cat atlas/AreaPlanes.lean
  sed '/^import /d' "$src"
  awk '/^theorem / { print "#print axioms DeepThought.AreaReset." $2 }' "$src"
} | cloud-lean > .build/AreaReset.log || { cat .build/AreaReset.log; exit 1; }
python3 -B models/axioms.py "$src" .build/AreaReset.log
