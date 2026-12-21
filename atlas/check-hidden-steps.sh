#!/bin/sh
set -eu
src=atlas/HiddenSteps.lean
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
  sed "1d" "$src"
  awk '/^theorem / { print "#print axioms DeepThought.HiddenSteps." $2 }' "$src"
} | cloud-lean > .build/HiddenSteps.log || { cat .build/HiddenSteps.log; exit 1; }
python3 -B models/axioms.py "$src" .build/HiddenSteps.log
