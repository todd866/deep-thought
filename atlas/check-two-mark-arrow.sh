#!/bin/sh
set -eu
src=atlas/TwoMarkArrow.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.TwoMarkArrow." $2 }' "$src"
} | cloud-lean > .build/TwoMarkArrow.log || { head -45 .build/TwoMarkArrow.log; exit 1; }
python3 -B models/axioms.py "$src" .build/TwoMarkArrow.log
