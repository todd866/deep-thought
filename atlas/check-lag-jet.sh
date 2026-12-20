#!/bin/sh
set -eu
src=atlas/LagJet.lean
mkdir -p .build
{
  cat atlas/LagContrast.lean; tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.LagJet." $2 }' "$src"
} | cloud-lean > .build/LagJet.log || { cat .build/LagJet.log; exit 1; }
python3 -B models/axioms.py "$src" .build/LagJet.log
