#!/bin/sh
set -eu
src=atlas/MomentExchange.lean
mkdir -p .build
{
  cat atlas/MomentNetwork.lean; sed "/^import /d" atlas/MomentEnergy.lean atlas/MomentRepair.lean atlas/MomentMemory.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.MomentExchange." $2 }' "$src"
} | cloud-lean > .build/MomentExchange.log || { cat .build/MomentExchange.log; exit 1; }
python3 -B models/axioms.py "$src" .build/MomentExchange.log
