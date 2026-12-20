#!/bin/sh
set -eu
src=atlas/PhaseIncidence.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.PhaseIncidence." $2 }' "$src"
} | cloud-lean > .build/PhaseIncidence.log || { cat .build/PhaseIncidence.log; exit 1; }
python3 -B models/axioms.py "$src" .build/PhaseIncidence.log
