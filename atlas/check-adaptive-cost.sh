#!/bin/sh
set -eu
src=atlas/AdaptiveCost.lean
mkdir -p .build
{
  cat atlas/PathPop.lean
  tail -n +2 atlas/Alphabet.lean
  tail -n +2 atlas/MessageCost.lean
  tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.AdaptiveCost." $2 }' "$src"
} | cloud-lean > .build/AdaptiveCost.log || { cat .build/AdaptiveCost.log; exit 1; }
python3 -B models/axioms.py "$src" .build/AdaptiveCost.log
