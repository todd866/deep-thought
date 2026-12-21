#!/bin/sh
set -eu
src=atlas/ContinuousFlip.lean
mkdir -p .build
{
  cat atlas/PhaseClearance.lean
  sed "1d" atlas/FivePhase.lean
  sed "1,2d" atlas/TorusPatch.lean
  sed "1d" atlas/CubeMap.lean
  sed "1,2d" atlas/PackedPhase.lean
  sed "1d" atlas/PhaseCommand.lean
  sed "1d" atlas/Twist.lean
  sed "1d" atlas/Rigid.lean
  sed "1d" atlas/Seven.lean
  sed "1d" atlas/HiddenSteps.lean
  sed "1d" atlas/WindingFlip.lean
  sed "1d" "$src"
  awk '/^theorem / { print "#print axioms DeepThought.ContinuousFlip." $2 }' "$src"
} | cloud-lean > .build/ContinuousFlip.log || { cat .build/ContinuousFlip.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ContinuousFlip.log
