#!/bin/sh
set -eu
src=atlas/GoalTape.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.GoalTape." $2 }' "$src"
} | cloud-lean > .build/GoalTape.log || { head -45 .build/GoalTape.log; exit 1; }
python3 -B models/axioms.py "$src" .build/GoalTape.log
