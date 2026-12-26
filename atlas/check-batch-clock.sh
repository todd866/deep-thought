#!/bin/sh
set -eu
src=atlas/BatchClock.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.BatchClock." $2 }' "$src"
} | cloud-lean > .build/BatchClock.log || { cat .build/BatchClock.log; exit 1; }
python3 -B models/axioms.py "$src" .build/BatchClock.log
