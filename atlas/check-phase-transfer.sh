#!/bin/sh
set -eu
src=atlas/PhaseTransfer.lean
mkdir -p .build
{
  cat atlas/PhaseObstruction.lean; tail -n +2 atlas/PhaseProbes.lean; tail -n +2 atlas/PhaseProgram.lean
  tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.PhaseTransfer." $2 }' "$src"
} | cloud-lean > .build/PhaseTransfer.log || { cat .build/PhaseTransfer.log; exit 1; }
python3 -B models/axioms.py "$src" .build/PhaseTransfer.log
