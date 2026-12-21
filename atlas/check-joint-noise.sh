#!/bin/sh
set -eu
src=atlas/JointNoise.lean
mkdir -p .build
{
  cat atlas/HarmonicGrid.lean; tail -n +2 atlas/PhaseLockGrid.lean; tail -n +2 atlas/HarmonicOrder.lean; tail -n +2 atlas/HarmonicJitter.lean; tail -n +2 atlas/HarmonicSlack.lean; tail -n +4 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.JointNoise." $2 }' "$src"
} | cloud-lean > .build/JointNoise.log || { cat .build/JointNoise.log; exit 1; }
python3 -B models/axioms.py "$src" .build/JointNoise.log
