#!/bin/sh
set -eu
src=atlas/Bending.lean
mkdir -p .build
{
  cat atlas/HiddenJet.lean
  sed "/^import HiddenJet$/d" "$src"
  awk '/^theorem / { print "#print axioms DeepThought.Bending." $2 }' "$src"
} | cloud-lean > .build/Bending.log || { cat .build/Bending.log; exit 1; }
python3 -B models/axioms.py "$src" .build/Bending.log
