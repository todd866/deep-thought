#!/bin/sh
# Run at the repository root, with the standard cloud-lean mathlib worker.
set -eu
src=atlas/EchoJets.lean
mkdir -p .build
{
  cat atlas/AlignedTail.lean; sed "/^import /d" atlas/EchoBudget.lean atlas/ShrinkingEcho.lean atlas/EchoCriterion.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.EchoJets." $2 }' "$src"
} | cloud-lean > .build/EchoJets.log || { cat .build/EchoJets.log; exit 1; }
python3 -B models/axioms.py "$src" .build/EchoJets.log
