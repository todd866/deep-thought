#!/bin/sh
set -eu
src=atlas/PhaseFrequency.lean
mkdir -p .build
{
  cat atlas/PhaseIncidence.lean; tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.PhaseFrequency." $2 }' "$src"
} | cloud-lean > .build/PhaseFrequency.log || { cat .build/PhaseFrequency.log; exit 1; }
python3 -B models/axioms.py "$src" .build/PhaseFrequency.log
