#!/bin/sh
set -eu
src=atlas/BathOptimum.lean
mkdir -p .build
{
  cat atlas/SyncBudget.lean; sed "/^import /d" atlas/SyncCounter.lean atlas/SyncBath.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.BathOptimum." $2 }' "$src"
} | cloud-lean > .build/BathOptimum.log || { cat .build/BathOptimum.log; exit 1; }
python3 -B models/axioms.py "$src" .build/BathOptimum.log
