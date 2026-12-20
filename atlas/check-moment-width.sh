#!/bin/sh
# Run at the repository root, with the standard cloud-lean mathlib worker.
set -eu
src=atlas/MomentWidth.lean
mkdir -p .build
{
  cat atlas/AlignedTail.lean; sed "/^import /d" atlas/EchoBudget.lean atlas/ShrinkingEcho.lean atlas/EchoCriterion.lean atlas/EchoJets.lean atlas/EchoMoments.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.MomentWidth." $2 }' "$src"
} | cloud-lean > .build/MomentWidth.log || { cat .build/MomentWidth.log; exit 1; }
python3 -B models/axioms.py "$src" .build/MomentWidth.log
