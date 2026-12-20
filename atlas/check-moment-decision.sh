#!/bin/sh
# Run at the repository root, with the standard cloud-lean mathlib worker.
set -eu
src=atlas/MomentDecision.lean
mkdir -p .build
{
  cat atlas/AlignedTail.lean; sed "/^import /d" atlas/EchoBudget.lean atlas/ShrinkingEcho.lean atlas/EchoCriterion.lean atlas/EchoJets.lean atlas/EchoMoments.lean atlas/MomentWidth.lean atlas/MomentCube.lean atlas/MomentFreedom.lean atlas/MomentAccess.lean atlas/MomentRoute.lean atlas/MomentFeedback.lean atlas/MomentCone.lean atlas/MomentDuplex.lean atlas/MomentCascade.lean atlas/MomentTrace.lean atlas/MomentLens.lean atlas/MomentTopology.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.MomentDecision." $2 }' "$src"
} | cloud-lean > .build/MomentDecision.log || { cat .build/MomentDecision.log; exit 1; }
python3 -B models/axioms.py "$src" .build/MomentDecision.log
