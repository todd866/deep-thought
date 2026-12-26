#!/bin/sh
set -eu
src=atlas/GoalHold.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.GoalHold." $2 }' "$src"
} | cloud-lean > .build/GoalHold.log || { head -45 .build/GoalHold.log; exit 1; }
python3 -B models/axioms.py "$src" .build/GoalHold.log
