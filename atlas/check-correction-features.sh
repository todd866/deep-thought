#!/bin/sh
set -eu
src=atlas/CorrectionFeatures.lean
mkdir -p .build
{
  cat atlas/CurvatureTable.lean
  sed "/^import CurvatureTable$/d" atlas/NormalBudget.lean
  sed "/^import NormalBudget$/d" "$src"
  awk '/^theorem / { print "#print axioms DeepThought.CorrectionFeatures." $2 }' "$src"
} | cloud-lean > .build/CorrectionFeatures.log || { cat .build/CorrectionFeatures.log; exit 1; }
python3 -B models/axioms.py "$src" .build/CorrectionFeatures.log
