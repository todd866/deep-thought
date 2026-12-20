#!/bin/sh
set -eu
src=atlas/CurvatureTable.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.CurvatureTable." $2 }' "$src"
} | cloud-lean > .build/CurvatureTable.log || { cat .build/CurvatureTable.log; exit 1; }
python3 -B models/axioms.py "$src" .build/CurvatureTable.log
