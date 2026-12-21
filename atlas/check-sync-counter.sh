#!/bin/sh
set -eu
src=atlas/SyncCounter.lean
mkdir -p .build
{
  cat atlas/SyncBudget.lean; sed "/^import /d" "$src"
  awk '/^theorem / { print "#print axioms DeepThought.SyncCounter." $2 }' "$src"
} | cloud-lean > .build/SyncCounter.log || { cat .build/SyncCounter.log; exit 1; }
python3 -B models/axioms.py "$src" .build/SyncCounter.log
