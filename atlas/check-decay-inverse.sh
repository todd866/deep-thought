#!/bin/sh
set -eu
src=atlas/DecayInverse.lean
mkdir -p .build
{
  cat atlas/DecayIntervals.lean; tail -n +2 atlas/DecayGreen.lean; tail -n +2 atlas/SilentDilation.lean; tail -n +3 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.DecayInverse." $2 }' "$src"
} | cloud-lean > .build/DecayInverse.log || { cat .build/DecayInverse.log; exit 1; }
python3 -B models/axioms.py "$src" .build/DecayInverse.log
