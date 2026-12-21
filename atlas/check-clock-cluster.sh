#!/bin/sh
set -eu
src=atlas/ClockCluster.lean
mkdir -p .build
{
  cat atlas/ClockStarts.lean
  sed '/^import /d' "$src"
  awk '/^theorem / { print "#print axioms DeepThought.ClockCluster." $2 }' "$src"
} | cloud-lean > .build/ClockCluster.log || { cat .build/ClockCluster.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ClockCluster.log
