#!/bin/sh
set -eu
src=atlas/DecayGreen.lean
mkdir -p .build
{
  cat atlas/DecayIntervals.lean; tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.DecayGreen." $2 }' "$src"
} | cloud-lean > .build/DecayGreen.log || { cat .build/DecayGreen.log; exit 1; }
python3 -B models/axioms.py "$src" .build/DecayGreen.log
