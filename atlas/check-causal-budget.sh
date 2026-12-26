#!/bin/sh
set -eu
src=atlas/CausalBudget.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.CausalBudget." $2 }' "$src"
} | cloud-lean > .build/CausalBudget.log || { cat .build/CausalBudget.log; exit 1; }
python3 -B models/axioms.py "$src" .build/CausalBudget.log
