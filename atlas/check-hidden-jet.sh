#!/bin/sh
set -eu
src=atlas/HiddenJet.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.HiddenJet." $2 }' "$src"
} | cloud-lean > .build/HiddenJet.log || { cat .build/HiddenJet.log; exit 1; }
python3 -B models/axioms.py "$src" .build/HiddenJet.log
