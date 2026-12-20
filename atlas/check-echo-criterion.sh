#!/bin/sh
# Run at the repository root, with the standard cloud-lean mathlib worker.
set -eu
src=atlas/EchoCriterion.lean
mkdir -p .build
{
  cat atlas/AlignedTail.lean; sed "/^import /d" atlas/EchoBudget.lean atlas/ShrinkingEcho.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.EchoCriterion." $2 }' "$src"
} | cloud-lean > .build/EchoCriterion.log || { cat .build/EchoCriterion.log; exit 1; }
python3 -B models/axioms.py "$src" .build/EchoCriterion.log
