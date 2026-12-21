#!/bin/sh
set -eu
src=atlas/SelectorRing.lean
mkdir -p .build
{
  cat atlas/SelectorHistory.lean; sed "/^import /d" "$src"
  awk '/^theorem / { print "#print axioms DeepThought.SelectorRing." $2 }' "$src"
} | cloud-lean > .build/SelectorRing.log || { cat .build/SelectorRing.log; exit 1; }
python3 -B models/axioms.py "$src" .build/SelectorRing.log
