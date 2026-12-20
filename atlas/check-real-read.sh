#!/bin/sh
# Run at the repository root, with the standard cloud-lean mathlib worker.
set -eu
src=atlas/RealRead.lean
mkdir -p .build
{
  cat atlas/SparseEar.lean
  sed "/^import SparseEar$/d" "$src"
  awk '/^theorem / { print "#print axioms DeepThought.RealRead." $2 }' "$src"
} | cloud-lean > .build/RealRead.log || { cat .build/RealRead.log; exit 1; }
python3 -B models/axioms.py "$src" .build/RealRead.log
