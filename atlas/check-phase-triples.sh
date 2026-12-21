#!/bin/sh
set -eu
src=atlas/PhaseTriples.lean
mkdir -p .build
{
  cat atlas/PhaseDeadline.lean; tail -n +2 atlas/FastPhase.lean; tail -n +2 atlas/SpacedPhase.lean; tail -n +2 atlas/PhaseAvoidance.lean; tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.PhaseTriples." $2 }' "$src"
} | cloud-lean > .build/PhaseTriples.log || { cat .build/PhaseTriples.log; exit 1; }
python3 -B models/axioms.py "$src" .build/PhaseTriples.log
