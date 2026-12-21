#!/bin/sh
set -eu
src=atlas/SyncBath.lean
mkdir -p .build
{
  cat atlas/SyncBudget.lean; sed "/^import /d" atlas/SyncCounter.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.SyncBath." $2 }' "$src"
} | cloud-lean > .build/SyncBath.log || { cat .build/SyncBath.log; exit 1; }
python3 -B models/axioms.py "$src" .build/SyncBath.log
