#!/bin/sh
set -eu
src=atlas/BlindRigidity.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.BlindRigidity." $2 }' "$src"
} | cloud-lean > .build/BlindRigidity.log || { cat .build/BlindRigidity.log; exit 1; }
python3 -B models/axioms.py "$src" .build/BlindRigidity.log
