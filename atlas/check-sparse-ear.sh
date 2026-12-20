#!/bin/sh
# Run at the repository root, with the standard cloud-lean mathlib worker.
set -eu
src=atlas/SparseEar.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.SparseEar." $2 }' "$src"
} | cloud-lean > .build/SparseEar.log || { cat .build/SparseEar.log; exit 1; }
python3 -B models/axioms.py "$src" .build/SparseEar.log
