#!/bin/sh
set -eu
src=atlas/MessageCost.lean
mkdir -p .build
{
  cat atlas/PathPop.lean
  tail -n +2 atlas/Alphabet.lean
  tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.MessageCost." $2 }' "$src"
} | cloud-lean > .build/MessageCost.log || { cat .build/MessageCost.log; exit 1; }
python3 -B models/axioms.py "$src" .build/MessageCost.log
