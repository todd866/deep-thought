#!/bin/sh
set -eu
src=atlas/BoundaryPhase.lean
mkdir -p .build
{
  cat atlas/HarmonicGrid.lean; tail -n +2 atlas/HarmonicJitter.lean; tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.BoundaryPhase." $2 }' "$src"
} | cloud-lean > .build/BoundaryPhase.log || { cat .build/BoundaryPhase.log; exit 1; }
python3 -B models/axioms.py "$src" .build/BoundaryPhase.log
