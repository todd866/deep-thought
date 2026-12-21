#!/bin/sh
set -eu
src=atlas/PhaseCrossing.lean
mkdir -p .build
{
  cat atlas/PhaseDeadline.lean; tail -n +2 atlas/FastPhase.lean; tail -n +2 atlas/ShortPeriods.lean; tail -n +2 atlas/SineClock.lean; tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.PhaseCrossing." $2 }' "$src"
} | cloud-lean > .build/PhaseCrossing.log || { cat .build/PhaseCrossing.log; exit 1; }
python3 -B models/axioms.py "$src" .build/PhaseCrossing.log
