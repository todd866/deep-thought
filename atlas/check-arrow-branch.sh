#!/bin/sh
set -eu
src=atlas/ArrowBranch.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.ArrowBranch." $2 }' "$src"
} | cloud-lean > .build/ArrowBranch.log || { head -45 .build/ArrowBranch.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ArrowBranch.log
