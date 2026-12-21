#!/bin/sh
set -eu
src=atlas/SineClock.lean
mkdir -p .build
{
  cat atlas/PhaseDeadline.lean; tail -n +2 atlas/FastPhase.lean; tail -n +2 atlas/ShortPeriods.lean; tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.SineClock." $2 }' "$src"
} | cloud-lean > .build/SineClock.log || { cat .build/SineClock.log; exit 1; }
python3 -B models/axioms.py "$src" .build/SineClock.log
