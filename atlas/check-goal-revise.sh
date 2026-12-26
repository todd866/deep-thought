#!/bin/sh
set -eu
src=atlas/GoalRevise.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.GoalRevise." $2 }' "$src"
} | cloud-lean > .build/GoalRevise.log || { head -45 .build/GoalRevise.log; exit 1; }
python3 -B models/axioms.py "$src" .build/GoalRevise.log
