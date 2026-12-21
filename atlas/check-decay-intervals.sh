#!/bin/sh
set -eu
src=atlas/DecayIntervals.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.DecayIntervals." $2 }' "$src"
} | cloud-lean > .build/DecayIntervals.log || { cat .build/DecayIntervals.log; exit 1; }
python3 -B models/axioms.py "$src" .build/DecayIntervals.log
