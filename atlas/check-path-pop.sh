#!/bin/sh
set -eu
src=atlas/PathPop.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.PathPop." $2 }' "$src"
} | cloud-lean > .build/PathPop.log || { cat .build/PathPop.log; exit 1; }
python3 -B models/axioms.py "$src" .build/PathPop.log
