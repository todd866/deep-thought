#!/bin/sh
set -eu
src=atlas/DecayThreshold.lean
mkdir -p .build
{
  cat atlas/SilentDilation.lean; tail -n +2 atlas/ScalarReturn.lean; tail -n +3 atlas/RobustDecay.lean; tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.DecayThreshold." $2 }' "$src"
} | cloud-lean > .build/DecayThreshold.log || { cat .build/DecayThreshold.log; exit 1; }
python3 -B models/axioms.py "$src" .build/DecayThreshold.log
