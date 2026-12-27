#!/bin/sh
set -eu
src=atlas/BranchRule.lean
mkdir -p .build
{
  cat atlas/BranchTime.lean
  sed '/^import /d' "$src"
  awk '/^theorem / { print "#print axioms DeepThought.BranchRule." $2 }' "$src"
} | cloud-lean > .build/BranchRule.log || { cat .build/BranchRule.log; exit 1; }
python3 -B models/axioms.py "$src" .build/BranchRule.log
