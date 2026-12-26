#!/bin/sh
set -eu
src=atlas/ReturnRhythm.lean
mkdir -p .build
{
  cat atlas/ReturnPhase.lean
  tail -n +2 atlas/UnknownStep.lean
  tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.ReturnRhythm." $2 }' "$src"
} | cloud-lean > .build/ReturnRhythm.log || { cat .build/ReturnRhythm.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ReturnRhythm.log
