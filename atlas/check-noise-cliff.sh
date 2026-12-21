#!/bin/sh
set -eu
src=atlas/NoiseCliff.lean
mkdir -p .build
{
  cat atlas/HarmonicGrid.lean; tail -n +2 atlas/PhaseLockGrid.lean; tail -n +2 atlas/HarmonicOrder.lean; tail -n +2 atlas/HarmonicJitter.lean; tail -n +2 atlas/HarmonicSlack.lean; tail -n +4 atlas/JointNoise.lean; tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.NoiseCliff." $2 }' "$src"
} | cloud-lean > .build/NoiseCliff.log || { cat .build/NoiseCliff.log; exit 1; }
python3 -B models/axioms.py "$src" .build/NoiseCliff.log
