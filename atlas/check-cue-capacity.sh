#!/bin/sh
set -eu
src=atlas/CueCapacity.lean
mkdir -p .build
{
  cat atlas/SyncBudget.lean; sed "/^import /d" atlas/SyncCounter.lean atlas/CueReturn.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.CueCapacity." $2 }' "$src"
} | cloud-lean > .build/CueCapacity.log || { cat .build/CueCapacity.log; exit 1; }
python3 -B models/axioms.py "$src" .build/CueCapacity.log
