#!/bin/sh
set -eu
src=atlas/LocalReplay.lean
mkdir -p .build
{
  cat atlas/BlankDensity.lean
  sed '/^import BlankDensity$/d' "$src"
  awk '/^theorem / { print "#print axioms DeepThought.LocalReplay." $2 }' "$src"
} | cloud-lean > .build/LocalReplay.log || { head -60 .build/LocalReplay.log; exit 1; }
python3 -B models/axioms.py "$src" .build/LocalReplay.log
