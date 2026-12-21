#!/bin/sh
set -eu
src=atlas/ClockReadout.lean
mkdir -p .build
{
  cat atlas/ClockStarts.lean
  sed '/^import /d' atlas/ClockCluster.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.ClockReadout." $2 }' "$src"
} | cloud-lean > .build/ClockReadout.log || { cat .build/ClockReadout.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ClockReadout.log
