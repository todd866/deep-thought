#!/bin/sh
set -eu
src=atlas/SelectorHorizon.lean
mkdir -p .build
{
  cat atlas/SelectorHistory.lean; sed "/^import /d" atlas/SelectorRing.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.SelectorHorizon." $2 }' "$src"
} | cloud-lean > .build/SelectorHorizon.log || { cat .build/SelectorHorizon.log; exit 1; }
python3 -B models/axioms.py "$src" .build/SelectorHorizon.log
