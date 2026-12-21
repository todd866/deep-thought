#!/bin/sh
set -eu
src=atlas/LocalPhaseRepair.lean
mkdir -p .build
{
  cat atlas/PhaseDeadline.lean; tail -n +2 atlas/FastPhase.lean; tail -n +2 atlas/ShortPeriods.lean; tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.LocalPhaseRepair." $2 }' "$src"
} | cloud-lean > .build/LocalPhaseRepair.log || { cat .build/LocalPhaseRepair.log; exit 1; }
python3 -B models/axioms.py "$src" .build/LocalPhaseRepair.log
