#!/bin/sh
set -eu
src=atlas/HarmonicRead.lean
mkdir -p .build
{
  cat atlas/PhaseDeadline.lean; tail -n +2 atlas/FastPhase.lean; tail -n +2 atlas/ShortPeriods.lean; tail -n +2 atlas/LocalPhaseRepair.lean; tail -n +2 atlas/SineClock.lean; tail -n +3 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.HarmonicRead." $2 }' "$src"
} | cloud-lean > .build/HarmonicRead.log || { cat .build/HarmonicRead.log; exit 1; }
python3 -B models/axioms.py "$src" .build/HarmonicRead.log
