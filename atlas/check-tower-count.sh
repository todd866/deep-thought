#!/bin/sh
set -eu
src=atlas/TowerCount.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.TowerCount." $2 }' "$src"
} | cloud-lean > .build/TowerCount.log || { head -45 .build/TowerCount.log; exit 1; }
python3 -B models/axioms.py "$src" .build/TowerCount.log
