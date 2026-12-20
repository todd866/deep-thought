#!/bin/sh
set -eu
src=atlas/CurvatureCost.lean
mkdir -p .build
{
  cat atlas/CurvatureTable.lean
  sed "/^import CurvatureTable$/d" "$src"
  awk '/^theorem / { print "#print axioms DeepThought.CurvatureCost." $2 }' "$src"
} | cloud-lean > .build/CurvatureCost.log || { cat .build/CurvatureCost.log; exit 1; }
python3 -B models/axioms.py "$src" .build/CurvatureCost.log
