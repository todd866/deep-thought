#!/bin/sh
set -eu
src=atlas/ConcurrentClock.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.ConcurrentClock." $2 }' "$src"
} | cloud-lean > .build/ConcurrentClock.log || { head -45 .build/ConcurrentClock.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ConcurrentClock.log
