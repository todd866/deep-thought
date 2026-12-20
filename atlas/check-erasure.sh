#!/bin/sh
# Run at the repository root, with the standard cloud-lean mathlib worker.
set -eu
src=atlas/Erasure.lean
mkdir -p .build
{
  cat atlas/SparseEar.lean
  sed '/^import /d' atlas/RealRead.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.Erasure." $2 }' "$src"
} | cloud-lean > .build/Erasure.log || { cat .build/Erasure.log; exit 1; }
python3 -B models/axioms.py "$src" .build/Erasure.log
