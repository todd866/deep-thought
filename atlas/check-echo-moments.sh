#!/bin/sh
# Run at the repository root, with the standard cloud-lean mathlib worker.
set -eu
src=atlas/EchoMoments.lean
mkdir -p .build
{
  cat atlas/AlignedTail.lean; sed "/^import /d" atlas/EchoBudget.lean atlas/ShrinkingEcho.lean atlas/EchoCriterion.lean atlas/EchoJets.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.EchoMoments." $2 }' "$src"
} | cloud-lean > .build/EchoMoments.log || { cat .build/EchoMoments.log; exit 1; }
python3 -B models/axioms.py "$src" .build/EchoMoments.log
