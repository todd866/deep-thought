#!/bin/sh
set -eu
src=atlas/ArrowBudget.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.ArrowBudget." $2 }' "$src"
} | cloud-lean > .build/ArrowBudget.log || { head -45 .build/ArrowBudget.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ArrowBudget.log
