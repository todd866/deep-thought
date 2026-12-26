#!/bin/sh
set -eu
src=atlas/ArrowRate.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.ArrowRate." $2 }' "$src"
} | cloud-lean > .build/ArrowRate.log || { head -45 .build/ArrowRate.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ArrowRate.log
