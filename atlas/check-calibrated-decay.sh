#!/bin/sh
set -eu
src=atlas/CalibratedDecay.lean
mkdir -p .build
{
  cat atlas/SilentDilation.lean; tail -n +2 atlas/ScalarReturn.lean; tail -n +3 atlas/RobustDecay.lean; tail -n +2 atlas/DecayThreshold.lean; tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.CalibratedDecay." $2 }' "$src"
} | cloud-lean > .build/CalibratedDecay.log || { cat .build/CalibratedDecay.log; exit 1; }
python3 -B models/axioms.py "$src" .build/CalibratedDecay.log
