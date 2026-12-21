#!/bin/sh
set -eu
src=atlas/PeriodBudget.lean
mkdir -p .build
{
  cat atlas/PhaseDeadline.lean; tail -n +2 atlas/FastPhase.lean; tail -n +2 atlas/ShortPeriods.lean; tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.PeriodBudget." $2 }' "$src"
} | cloud-lean > .build/PeriodBudget.log || { cat .build/PeriodBudget.log; exit 1; }
python3 -B models/axioms.py "$src" .build/PeriodBudget.log
