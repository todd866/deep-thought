#!/bin/sh
set -eu
src=atlas/ArrowPeriod.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.ArrowPeriod." $2 }' "$src"
} | cloud-lean > .build/ArrowPeriod.log || { head -45 .build/ArrowPeriod.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ArrowPeriod.log
