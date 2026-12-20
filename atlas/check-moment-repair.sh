#!/bin/sh
set -eu
src=atlas/MomentRepair.lean
mkdir -p .build
{
  cat atlas/MomentNetwork.lean; sed "/^import /d" atlas/MomentEnergy.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.MomentRepair." $2 }' "$src"
} | cloud-lean > .build/MomentRepair.log || { cat .build/MomentRepair.log; exit 1; }
python3 -B models/axioms.py "$src" .build/MomentRepair.log
