#!/bin/sh
set -eu
src=atlas/BranchStore.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.BranchStore." $2 }' "$src"
} | cloud-lean > .build/BranchStore.log || { cat .build/BranchStore.log; exit 1; }
python3 -B models/axioms.py "$src" .build/BranchStore.log
