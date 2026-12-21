#!/bin/sh
set -eu
src=atlas/PhaseMargin.lean
mkdir -p .build
{
  cat atlas/PhaseObstruction.lean; tail -n +2 atlas/PhaseProbes.lean; tail -n +2 atlas/PhaseProgram.lean; tail -n +2 atlas/PhaseTransfer.lean
  tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.PhaseMargin." $2 }' "$src"
} | cloud-lean > .build/PhaseMargin.log || { cat .build/PhaseMargin.log; exit 1; }
python3 -B models/axioms.py "$src" .build/PhaseMargin.log
