#!/bin/sh
set -eu
src=atlas/GapOrbit.lean
mkdir -p .build
{
  cat atlas/GapWords.lean; tail -n +2 atlas/PhaseDeadline.lean; tail -n +3 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.GapOrbit." $2 }' "$src"
} | cloud-lean > .build/GapOrbit.log || { cat .build/GapOrbit.log; exit 1; }
python3 -B models/axioms.py "$src" .build/GapOrbit.log
