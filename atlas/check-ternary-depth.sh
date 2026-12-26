#!/bin/sh
set -eu
src=atlas/TernaryDepth.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.TernaryDepth." $2 }' "$src"
} | cloud-lean > .build/TernaryDepth.log || { cat .build/TernaryDepth.log; exit 1; }
python3 -B models/axioms.py "$src" .build/TernaryDepth.log
