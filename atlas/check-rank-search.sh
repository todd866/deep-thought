#!/bin/sh
set -eu
src=atlas/RankSearch.lean
mkdir -p .build
{
  cat atlas/PhaseObstruction.lean; tail -n +2 atlas/PhaseProbes.lean; tail -n +2 atlas/PhaseProgram.lean; tail -n +2 atlas/PhaseTransfer.lean; tail -n +2 atlas/PhaseMargin.lean; tail -n +2 atlas/PhaseWindow.lean; tail -n +2 atlas/PhaseFrontier.lean; tail -n +2 atlas/PhasePool.lean; tail -n +2 atlas/PhaseSigns.lean; tail -n +2 atlas/PhaseContrast.lean; tail -n +2 atlas/PhaseRingRead.lean; tail -n +2 atlas/PhaseTrigger.lean; tail -n +2 atlas/PhaseControl.lean; tail -n +2 atlas/PhaseMoving.lean; tail -n +2 atlas/PhaseAxis.lean; tail -n +2 atlas/PhaseWordLoad.lean; tail -n +2 atlas/PulsePackingLimit.lean; tail -n +2 atlas/PulseBox.lean; tail -n +2 atlas/PulseRank.lean; tail -n +2 atlas/RankNoise.lean; tail -n +2 atlas/RankCeiling.lean
  tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.RankSearch." $2 }' "$src"
} | cloud-lean > .build/RankSearch.log || { cat .build/RankSearch.log; exit 1; }
python3 -B models/axioms.py "$src" .build/RankSearch.log
