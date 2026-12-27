#!/bin/sh
set -eu
src=atlas/BranchTime.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.BranchTime." $2 }' "$src"
} | cloud-lean > .build/BranchTime.log || { head -45 .build/BranchTime.log; exit 1; }
python3 -B models/axioms.py "$src" .build/BranchTime.log
