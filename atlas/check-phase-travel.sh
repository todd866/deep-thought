#!/bin/sh
set -eu
src=atlas/PhaseTravel.lean
mkdir -p .build
{
  cat atlas/HarmonicGrid.lean; tail -n +2 atlas/HarmonicJitter.lean; tail -n +2 atlas/BoundaryPhase.lean; tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.PhaseTravel." $2 }' "$src"
} | cloud-lean > .build/PhaseTravel.log || { cat .build/PhaseTravel.log; exit 1; }
python3 -B models/axioms.py "$src" .build/PhaseTravel.log
