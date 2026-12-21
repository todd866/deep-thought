#!/bin/sh
set -eu
src=atlas/Gather.lean
mkdir -p .build
{
  cat atlas/PathPop.lean
  tail -n +2 atlas/Alphabet.lean
  tail -n +2 atlas/MessageCost.lean
  tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.Gather." $2 }' "$src"
} | cloud-lean > .build/Gather.log || { cat .build/Gather.log; exit 1; }
python3 -B models/axioms.py "$src" .build/Gather.log
