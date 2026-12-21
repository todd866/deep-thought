#!/bin/sh
set -eu
src=atlas/ClockStarts.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.ClockStarts." $2 }' "$src"
} | cloud-lean > .build/ClockStarts.log || { cat .build/ClockStarts.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ClockStarts.log
