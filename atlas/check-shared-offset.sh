#!/bin/sh
set -eu
src=atlas/SharedOffset.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.SharedOffset." $2 }' "$src"
} | cloud-lean > .build/SharedOffset.log || { cat .build/SharedOffset.log; exit 1; }
python3 -B models/axioms.py "$src" .build/SharedOffset.log
