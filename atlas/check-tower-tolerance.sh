#!/bin/sh
set -eu
src=atlas/TowerTolerance.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.TowerTolerance." $2 }' "$src"
} | cloud-lean > .build/TowerTolerance.log || { head -45 .build/TowerTolerance.log; exit 1; }
python3 -B models/axioms.py "$src" .build/TowerTolerance.log
