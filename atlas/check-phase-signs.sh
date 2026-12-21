#!/bin/sh
set -eu
src=atlas/PhaseSigns.lean
mkdir -p .build
{
  cat atlas/PhaseObstruction.lean; tail -n +2 atlas/PhaseProbes.lean; tail -n +2 atlas/PhaseProgram.lean; tail -n +2 atlas/PhaseTransfer.lean; tail -n +2 atlas/PhaseMargin.lean; tail -n +2 atlas/PhaseWindow.lean; tail -n +2 atlas/PhaseFrontier.lean; tail -n +2 atlas/PhasePool.lean
  tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.PhaseSigns." $2 }' "$src"
} | cloud-lean > .build/PhaseSigns.log || { cat .build/PhaseSigns.log; exit 1; }
python3 -B models/axioms.py "$src" .build/PhaseSigns.log
