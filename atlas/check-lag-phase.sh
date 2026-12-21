#!/bin/sh
set -eu
src=atlas/LagPhase.lean
mkdir -p .build
{
  cat atlas/LagWindow.lean; tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.LagPhase." $2 }' "$src"
} | cloud-lean > .build/LagPhase.log || { cat .build/LagPhase.log; exit 1; }
python3 -B models/axioms.py "$src" .build/LagPhase.log
