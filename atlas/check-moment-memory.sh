#!/bin/sh
set -eu
src=atlas/MomentMemory.lean
mkdir -p .build
{
  cat atlas/MomentNetwork.lean; sed "/^import /d" atlas/MomentEnergy.lean atlas/MomentRepair.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.MomentMemory." $2 }' "$src"
} | cloud-lean > .build/MomentMemory.log || { cat .build/MomentMemory.log; exit 1; }
python3 -B models/axioms.py "$src" .build/MomentMemory.log
