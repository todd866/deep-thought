#!/bin/sh
set -eu
src=atlas/Turnover.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.Turnover." $2 }' "$src"
} | cloud-lean > .build/Turnover.log || { cat .build/Turnover.log; exit 1; }
python3 -B models/axioms.py "$src" .build/Turnover.log
