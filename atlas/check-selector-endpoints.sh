#!/bin/sh
set -eu
src=atlas/SelectorEndpoints.lean
mkdir -p .build
{
  cat atlas/SelectorHistory.lean; sed "/^import /d" atlas/SelectorRing.lean atlas/SelectorHorizon.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.SelectorEndpoints." $2 }' "$src"
} | cloud-lean > .build/SelectorEndpoints.log || { cat .build/SelectorEndpoints.log; exit 1; }
python3 -B models/axioms.py "$src" .build/SelectorEndpoints.log
