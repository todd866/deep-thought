#!/bin/sh
set -eu
src=atlas/ReturnBudget.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.ReturnBudget." $2 }' "$src"
} | cloud-lean > .build/ReturnBudget.log || { cat .build/ReturnBudget.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ReturnBudget.log
