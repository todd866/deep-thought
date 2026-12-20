#!/bin/sh
# Run at the repository root, with the standard cloud-lean mathlib worker.
set -eu
src=atlas/OneSpare.lean
mkdir -p .build
{
  cat atlas/SparseEar.lean
  sed '/^import /d' atlas/RealRead.lean atlas/Erasure.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.OneSpare." $2 }' "$src"
} | cloud-lean > .build/OneSpare.log || { cat .build/OneSpare.log; exit 1; }
python3 -B models/axioms.py "$src" .build/OneSpare.log
