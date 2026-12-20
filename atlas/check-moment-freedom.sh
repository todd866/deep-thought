#!/bin/sh
# Run at the repository root, with the standard cloud-lean mathlib worker.
set -eu
src=atlas/MomentFreedom.lean
mkdir -p .build
{
  cat atlas/AlignedTail.lean; sed "/^import /d" atlas/EchoBudget.lean atlas/ShrinkingEcho.lean atlas/EchoCriterion.lean atlas/EchoJets.lean atlas/EchoMoments.lean atlas/MomentWidth.lean atlas/MomentCube.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.MomentFreedom." $2 }' "$src"
} | cloud-lean > .build/MomentFreedom.log || { cat .build/MomentFreedom.log; exit 1; }
python3 -B models/axioms.py "$src" .build/MomentFreedom.log
