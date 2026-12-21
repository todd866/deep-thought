#!/bin/sh
set -eu
src=atlas/SpacedPhase.lean
mkdir -p .build
{
  cat atlas/PhaseDeadline.lean; tail -n +2 atlas/FastPhase.lean; tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.SpacedPhase." $2 }' "$src"
} | cloud-lean > .build/SpacedPhase.log || { cat .build/SpacedPhase.log; exit 1; }
python3 -B models/axioms.py "$src" .build/SpacedPhase.log
