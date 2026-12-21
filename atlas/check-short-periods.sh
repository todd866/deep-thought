#!/bin/sh
set -eu
src=atlas/ShortPeriods.lean
mkdir -p .build
{
  cat atlas/PhaseDeadline.lean; tail -n +2 atlas/FastPhase.lean; tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.ShortPeriods." $2 }' "$src"
} | cloud-lean > .build/ShortPeriods.log || { cat .build/ShortPeriods.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ShortPeriods.log
