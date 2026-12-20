#!/bin/sh
# Run at the repository root, with the standard cloud-lean mathlib worker.
set -eu
src=atlas/RepairBudget.lean
mkdir -p .build
{
  cat atlas/SparseEar.lean
  sed '/^import /d' atlas/RealRead.lean atlas/Erasure.lean atlas/OneSpare.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.RepairBudget." $2 }' "$src"
} | cloud-lean > .build/RepairBudget.log || { cat .build/RepairBudget.log; exit 1; }
python3 -B models/axioms.py "$src" .build/RepairBudget.log
