#!/bin/sh
set -eu
src=atlas/ProductCap.lean
mkdir -p .build
{
  cat atlas/CurvatureTable.lean
  sed "/^import CurvatureTable$/d" atlas/NormalBudget.lean
  sed "/^import NormalBudget$/d" atlas/CorrectionFeatures.lean
  sed "/^import CorrectionFeatures$/d" "$src"
  awk '/^theorem / { print "#print axioms DeepThought.ProductCap." $2 }' "$src"
} | cloud-lean > .build/ProductCap.log || { cat .build/ProductCap.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ProductCap.log
