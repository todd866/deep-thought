#!/bin/sh
set -eu
src=atlas/SlipSpacing.lean
mkdir -p .build
{
  cat atlas/HarmonicGrid.lean; tail -n +2 atlas/HarmonicJitter.lean; tail -n +2 atlas/BoundaryPhase.lean; tail -n +2 atlas/PhaseTravel.lean; tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.SlipSpacing." $2 }' "$src"
} | cloud-lean > .build/SlipSpacing.log || { cat .build/SlipSpacing.log; exit 1; }
python3 -B models/axioms.py "$src" .build/SlipSpacing.log
