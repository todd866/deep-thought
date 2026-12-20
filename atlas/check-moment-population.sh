#!/bin/sh
# Run at the repository root, with the standard cloud-lean mathlib worker.
set -eu
src=atlas/MomentPopulation.lean
mkdir -p .build
{
  cat atlas/AlignedTail.lean; sed "/^import /d" atlas/EchoBudget.lean atlas/ShrinkingEcho.lean atlas/EchoCriterion.lean atlas/EchoJets.lean atlas/EchoMoments.lean atlas/MomentWidth.lean atlas/MomentCube.lean atlas/MomentFreedom.lean atlas/MomentAccess.lean atlas/MomentRoute.lean atlas/MomentFeedback.lean atlas/MomentCone.lean atlas/MomentDuplex.lean atlas/MomentCascade.lean atlas/MomentTrace.lean atlas/MomentLens.lean atlas/MomentTopology.lean atlas/MomentDecision.lean atlas/MomentCommit.lean atlas/MomentDrift.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.MomentPopulation." $2 }' "$src"
} | cloud-lean > .build/MomentPopulation.log || { cat .build/MomentPopulation.log; exit 1; }
python3 -B models/axioms.py "$src" .build/MomentPopulation.log
