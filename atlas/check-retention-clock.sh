#!/bin/sh
set -eu
src=atlas/RetentionClock.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.RetentionClock." $2 }' "$src"
} | cloud-lean > .build/RetentionClock.log || { cat .build/RetentionClock.log; exit 1; }
python3 -B models/axioms.py "$src" .build/RetentionClock.log
