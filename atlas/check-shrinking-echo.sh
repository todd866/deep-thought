#!/bin/sh
# Run at the repository root, with the standard cloud-lean mathlib worker.
set -eu
src=atlas/ShrinkingEcho.lean
mkdir -p .build
{
  cat atlas/AlignedTail.lean; sed "/^import /d" atlas/EchoBudget.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.ShrinkingEcho." $2 }' "$src"
} | cloud-lean > .build/ShrinkingEcho.log || { cat .build/ShrinkingEcho.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ShrinkingEcho.log
