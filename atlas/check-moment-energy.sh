#!/bin/sh
set -eu
src=atlas/MomentEnergy.lean
mkdir -p .build
{
  cat atlas/MomentNetwork.lean; sed "/^import /d" "$src"
  awk '/^theorem / { print "#print axioms DeepThought.MomentEnergy." $2 }' "$src"
} | cloud-lean > .build/MomentEnergy.log || { cat .build/MomentEnergy.log; exit 1; }
python3 -B models/axioms.py "$src" .build/MomentEnergy.log
