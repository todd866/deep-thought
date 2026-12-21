#!/bin/sh
set -eu
src=atlas/LagWindow.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.LagWindow." $2 }' "$src"
} | cloud-lean > .build/LagWindow.log || { cat .build/LagWindow.log; exit 1; }
python3 -B models/axioms.py "$src" .build/LagWindow.log
