#!/bin/sh
set -eu
src=atlas/PhaseWindow.lean
mkdir -p .build
{
  cat atlas/PhaseObstruction.lean; tail -n +2 atlas/PhaseProbes.lean; tail -n +2 atlas/PhaseProgram.lean; tail -n +2 atlas/PhaseTransfer.lean; tail -n +2 atlas/PhaseMargin.lean
  tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.PhaseWindow." $2 }' "$src"
} | cloud-lean > .build/PhaseWindow.log || { cat .build/PhaseWindow.log; exit 1; }
python3 -B models/axioms.py "$src" .build/PhaseWindow.log
