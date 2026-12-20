#!/bin/sh
set -eu
src=atlas/MomentNetwork.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.MomentNetwork." $2 }' "$src"
} | cloud-lean > .build/MomentNetwork.log || { cat .build/MomentNetwork.log; exit 1; }
python3 -B models/axioms.py "$src" .build/MomentNetwork.log
