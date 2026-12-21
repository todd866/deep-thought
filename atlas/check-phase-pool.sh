#!/bin/sh
set -eu
src=atlas/PhasePool.lean
mkdir -p .build
{
  cat atlas/PhaseObstruction.lean; tail -n +2 atlas/PhaseProbes.lean; tail -n +2 atlas/PhaseProgram.lean; tail -n +2 atlas/PhaseTransfer.lean; tail -n +2 atlas/PhaseMargin.lean; tail -n +2 atlas/PhaseWindow.lean; tail -n +2 atlas/PhaseFrontier.lean
  tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.PhasePool." $2 }' "$src"
} | cloud-lean > .build/PhasePool.log || { cat .build/PhasePool.log; exit 1; }
python3 -B models/axioms.py "$src" .build/PhasePool.log
