#!/bin/sh
set -eu
src=atlas/TickNoise.lean
mkdir -p .build
{
  cat atlas/PhaseDeadline.lean; tail -n +2 atlas/FastPhase.lean; tail -n +2 atlas/ShortPeriods.lean; tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.TickNoise." $2 }' "$src"
} | cloud-lean > .build/TickNoise.log || { cat .build/TickNoise.log; exit 1; }
python3 -B models/axioms.py "$src" .build/TickNoise.log
