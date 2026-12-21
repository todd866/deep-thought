#!/bin/sh
set -eu
src=atlas/PhaseAvoidance.lean
mkdir -p .build
{
  cat atlas/PhaseDeadline.lean; tail -n +2 atlas/FastPhase.lean; tail -n +2 atlas/SpacedPhase.lean; tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.PhaseAvoidance." $2 }' "$src"
} | cloud-lean > .build/PhaseAvoidance.log || { cat .build/PhaseAvoidance.log; exit 1; }
python3 -B models/axioms.py "$src" .build/PhaseAvoidance.log
