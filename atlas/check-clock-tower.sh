#!/bin/sh
set -eu
src=atlas/ClockTower.lean
mkdir -p .build
{
  cat atlas/ClockStarts.lean
  sed '/^import /d' "$src"
  awk '/^theorem / { print "#print axioms DeepThought.ClockTower." $2 }' "$src"
} | cloud-lean > .build/ClockTower.log || { cat .build/ClockTower.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ClockTower.log
