#!/bin/sh
# Run at the repository root, with the standard cloud-lean mathlib worker.
set -eu
src=atlas/MomentAccess.lean
mkdir -p .build
{
  cat atlas/AlignedTail.lean; sed "/^import /d" atlas/EchoBudget.lean atlas/ShrinkingEcho.lean atlas/EchoCriterion.lean atlas/EchoJets.lean atlas/EchoMoments.lean atlas/MomentWidth.lean atlas/MomentCube.lean atlas/MomentFreedom.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.MomentAccess." $2 }' "$src"
} | cloud-lean > .build/MomentAccess.log || { cat .build/MomentAccess.log; exit 1; }
python3 -B models/axioms.py "$src" .build/MomentAccess.log
