#!/bin/sh
# Run at the repository root, with the standard cloud-lean mathlib worker.
set -eu
src=atlas/EchoBudget.lean
mkdir -p .build
{
  cat atlas/AlignedTail.lean; sed "/^import /d" "$src"
  awk '/^theorem / { print "#print axioms DeepThought.EchoBudget." $2 }' "$src"
} | cloud-lean > .build/EchoBudget.log || { cat .build/EchoBudget.log; exit 1; }
python3 -B models/axioms.py "$src" .build/EchoBudget.log
