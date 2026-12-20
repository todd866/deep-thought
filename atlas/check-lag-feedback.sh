#!/bin/sh
set -eu
src=atlas/LagFeedback.lean
mkdir -p .build
{
  cat atlas/LagContrast.lean; tail -n +2 atlas/LagDepth.lean; tail -n +2 atlas/LagBand.lean; tail -n +2 atlas/LagSpectrum.lean; tail -n +2 atlas/LagGrid.lean; tail -n +2 atlas/LagStairs.lean; tail -n +2 atlas/LagGeometry.lean; tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.LagFeedback." $2 }' "$src"
} | cloud-lean > .build/LagFeedback.log || { cat .build/LagFeedback.log; exit 1; }
python3 -B models/axioms.py "$src" .build/LagFeedback.log
