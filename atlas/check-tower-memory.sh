#!/bin/sh
set -eu
src=atlas/TowerMemory.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.TowerMemory." $2 }' "$src"
} | cloud-lean > .build/TowerMemory.log || { head -45 .build/TowerMemory.log; exit 1; }
python3 -B models/axioms.py "$src" .build/TowerMemory.log
