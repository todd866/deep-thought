#!/bin/sh
set -eu
src=atlas/SlipCode.lean
mkdir -p .build
{
  cat atlas/HarmonicGrid.lean; tail -n +2 atlas/HarmonicJitter.lean; tail -n +2 atlas/BoundaryPhase.lean; tail -n +2 atlas/PhaseTravel.lean; tail -n +2 atlas/SlipSpacing.lean; tail -n +2 atlas/SlipDrag.lean; tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.SlipCode." $2 }' "$src"
} | cloud-lean > .build/SlipCode.log || { cat .build/SlipCode.log; exit 1; }
python3 -B models/axioms.py "$src" .build/SlipCode.log
