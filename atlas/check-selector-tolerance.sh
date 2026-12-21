#!/bin/sh
set -eu
src=atlas/SelectorTolerance.lean
mkdir -p .build
{
  cat atlas/SelectorHistory.lean; sed "/^import /d" atlas/SelectorRing.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.SelectorTolerance." $2 }' "$src"
} | cloud-lean > .build/SelectorTolerance.log || { cat .build/SelectorTolerance.log; exit 1; }
python3 -B models/axioms.py "$src" .build/SelectorTolerance.log
