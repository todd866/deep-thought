#!/bin/sh
set -eu
src=atlas/LagDefect.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.LagDefect." $2 }' "$src"
} | cloud-lean > .build/LagDefect.log || { cat .build/LagDefect.log; exit 1; }
python3 -B models/axioms.py "$src" .build/LagDefect.log
