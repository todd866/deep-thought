#!/bin/sh
set -eu
src=atlas/ParityMotion.lean
mkdir -p .build
{
  cat atlas/PhaseObstruction.lean; tail -n +2 atlas/PhaseProbes.lean; tail -n +2 atlas/PhaseProgram.lean; tail -n +2 atlas/PhaseTransfer.lean; tail -n +2 atlas/PhaseMargin.lean; tail -n +2 atlas/PhaseWindow.lean; tail -n +2 atlas/PhaseFrontier.lean; tail -n +2 atlas/PhasePool.lean; tail -n +2 atlas/PhaseSigns.lean; tail -n +2 atlas/PhaseContrast.lean; tail -n +2 atlas/PhaseRingRead.lean; tail -n +2 atlas/PhaseTrigger.lean; tail -n +2 atlas/PhaseControl.lean; tail -n +2 atlas/PhaseMoving.lean; tail -n +2 atlas/PhaseAxis.lean; tail -n +2 atlas/PhaseWordLoad.lean; tail -n +2 atlas/PulsePackingLimit.lean; tail -n +2 atlas/PulseBox.lean; tail -n +2 atlas/PulseRank.lean; tail -n +2 atlas/RankNoise.lean; tail -n +2 atlas/RankCeiling.lean; tail -n +2 atlas/RankSearch.lean; tail -n +2 atlas/RankTree.lean; tail -n +2 atlas/RankJoint.lean; tail -n +2 atlas/RankParity.lean; tail -n +2 atlas/ParityEnergy.lean; tail -n +2 atlas/ParityThermal.lean
  tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.ParityMotion." $2 }' "$src"
} | cloud-lean > .build/ParityMotion.log || { cat .build/ParityMotion.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ParityMotion.log
