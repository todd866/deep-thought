#!/bin/sh
set -eu
src=atlas/PhaseProgram.lean
mkdir -p .build
{
  cat atlas/PhaseObstruction.lean; tail -n +2 atlas/PhaseProbes.lean
  tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.PhaseProgram." $2 }' "$src"
} | cloud-lean > .build/PhaseProgram.log || { cat .build/PhaseProgram.log; exit 1; }
python3 -B models/axioms.py "$src" .build/PhaseProgram.log
