#!/bin/sh
set -eu
src=atlas/MomentControl.lean
mkdir -p .build
{
  cat atlas/MomentNetwork.lean; sed "/^import /d" atlas/MomentEnergy.lean atlas/MomentRepair.lean atlas/MomentMemory.lean atlas/MomentExchange.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.MomentControl." $2 }' "$src"
} | cloud-lean > .build/MomentControl.log || { cat .build/MomentControl.log; exit 1; }
python3 -B models/axioms.py "$src" .build/MomentControl.log
