#!/bin/sh
set -eu
src=atlas/PhaseTrigger.lean
mkdir -p .build
{
  cat atlas/PhaseObstruction.lean; tail -n +2 atlas/PhaseProbes.lean; tail -n +2 atlas/PhaseProgram.lean; tail -n +2 atlas/PhaseTransfer.lean; tail -n +2 atlas/PhaseMargin.lean; tail -n +2 atlas/PhaseWindow.lean; tail -n +2 atlas/PhaseFrontier.lean; tail -n +2 atlas/PhasePool.lean; tail -n +2 atlas/PhaseSigns.lean; tail -n +2 atlas/PhaseContrast.lean; tail -n +2 atlas/PhaseRingRead.lean
  tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.PhaseTrigger." $2 }' "$src"
} | cloud-lean > .build/PhaseTrigger.log || { cat .build/PhaseTrigger.log; exit 1; }
python3 -B models/axioms.py "$src" .build/PhaseTrigger.log
