#!/bin/sh
# Run at the repository root, with the standard cloud-lean mathlib worker.
set -eu
src=atlas/MomentCone.lean
mkdir -p .build
{
  cat atlas/AlignedTail.lean; sed "/^import /d" atlas/EchoBudget.lean atlas/ShrinkingEcho.lean atlas/EchoCriterion.lean atlas/EchoJets.lean atlas/EchoMoments.lean atlas/MomentWidth.lean atlas/MomentCube.lean atlas/MomentFreedom.lean atlas/MomentAccess.lean atlas/MomentRoute.lean atlas/MomentFeedback.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.MomentCone." $2 }' "$src"
} | cloud-lean > .build/MomentCone.log || { cat .build/MomentCone.log; exit 1; }
python3 -B models/axioms.py "$src" .build/MomentCone.log
