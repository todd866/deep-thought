#!/bin/sh
set -eu
src=atlas/LagPlateau.lean
mkdir -p .build
{
  cat atlas/LagWindow.lean; tail -n +2 atlas/LagPhase.lean; tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.LagPlateau." $2 }' "$src"
} | cloud-lean > .build/LagPlateau.log || { cat .build/LagPlateau.log; exit 1; }
python3 -B models/axioms.py "$src" .build/LagPlateau.log
