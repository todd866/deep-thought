#!/bin/sh
set -eu
src=atlas/PhaseProbes.lean
mkdir -p .build
{
  cat atlas/PhaseObstruction.lean
  tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.PhaseProbes." $2 }' "$src"
} | cloud-lean > .build/PhaseProbes.log || { cat .build/PhaseProbes.log; exit 1; }
python3 -B models/axioms.py "$src" .build/PhaseProbes.log
