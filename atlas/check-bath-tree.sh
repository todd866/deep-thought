#!/bin/sh
set -eu
src=atlas/BathTree.lean
mkdir -p .build
{
  cat atlas/SyncBudget.lean; sed "/^import /d" atlas/SyncCounter.lean atlas/SyncBath.lean atlas/BathOptimum.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.BathTree." $2 }' "$src"
} | cloud-lean > .build/BathTree.log || { cat .build/BathTree.log; exit 1; }
python3 -B models/axioms.py "$src" .build/BathTree.log
