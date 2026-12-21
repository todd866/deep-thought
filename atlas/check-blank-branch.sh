#!/bin/sh
set -eu
src=atlas/BlankBranch.lean
mkdir -p .build
{
  cat atlas/HiddenTicks.lean
  sed '/^import /d' atlas/BranchStore.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.BlankBranch." $2 }' "$src"
} | cloud-lean > .build/BlankBranch.log || { cat .build/BlankBranch.log; exit 1; }
python3 -B models/axioms.py "$src" .build/BlankBranch.log
