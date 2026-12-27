#!/bin/sh
set -eu
src=atlas/EraseAge.lean
mkdir -p .build
{
  cat atlas/GoalHold.lean
  sed '/^import /d' "$src"
  awk '/^theorem / { print "#print axioms DeepThought.EraseAge." $2 }' "$src"
} | cloud-lean > .build/EraseAge.log || { cat .build/EraseAge.log; exit 1; }
python3 -B models/axioms.py "$src" .build/EraseAge.log
