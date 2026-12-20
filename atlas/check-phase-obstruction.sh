#!/bin/sh
set -eu
src=atlas/PhaseObstruction.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.PhaseObstruction." $2 }' "$src"
} | cloud-lean > .build/PhaseObstruction.log || { cat .build/PhaseObstruction.log; exit 1; }
python3 -B models/axioms.py "$src" .build/PhaseObstruction.log
