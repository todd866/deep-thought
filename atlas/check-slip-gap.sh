#!/bin/sh
set -eu
src=atlas/SlipGap.lean
mkdir -p .build
{
  cat atlas/HarmonicGrid.lean; tail -n +2 atlas/HarmonicJitter.lean; tail -n +2 atlas/BoundaryPhase.lean; tail -n +2 atlas/PhaseTravel.lean; tail -n +2 atlas/SlipSpacing.lean; tail -n +2 atlas/SlipDrag.lean; tail -n +2 atlas/SlipCode.lean; tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.SlipGap." $2 }' "$src"
} | cloud-lean > .build/SlipGap.log || { cat .build/SlipGap.log; exit 1; }
python3 -B models/axioms.py "$src" .build/SlipGap.log
