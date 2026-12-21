#!/bin/sh
set -eu
src=atlas/SelectorSpare.lean
mkdir -p .build
{
  cat atlas/SelectorHistory.lean; sed "/^import /d" atlas/SelectorRing.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.SelectorSpare." $2 }' "$src"
} | cloud-lean > .build/SelectorSpare.log || { cat .build/SelectorSpare.log; exit 1; }
python3 -B models/axioms.py "$src" .build/SelectorSpare.log
