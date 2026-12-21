#!/bin/sh
set -eu
src=atlas/FastPhase.lean
mkdir -p .build
{
  cat atlas/PhaseDeadline.lean; tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.FastPhase." $2 }' "$src"
} | cloud-lean > .build/FastPhase.log || { cat .build/FastPhase.log; exit 1; }
python3 -B models/axioms.py "$src" .build/FastPhase.log
