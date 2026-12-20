#!/bin/sh
# Run at the repository root, with the standard cloud-lean mathlib worker.
set -eu
src=atlas/MomentCascade.lean
mkdir -p .build
{
  cat atlas/AlignedTail.lean; sed "/^import /d" atlas/EchoBudget.lean atlas/ShrinkingEcho.lean atlas/EchoCriterion.lean atlas/EchoJets.lean atlas/EchoMoments.lean atlas/MomentWidth.lean atlas/MomentCube.lean atlas/MomentFreedom.lean atlas/MomentAccess.lean atlas/MomentRoute.lean atlas/MomentFeedback.lean atlas/MomentCone.lean atlas/MomentDuplex.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.MomentCascade." $2 }' "$src"
} | cloud-lean > .build/MomentCascade.log || { cat .build/MomentCascade.log; exit 1; }
python3 -B models/axioms.py "$src" .build/MomentCascade.log
