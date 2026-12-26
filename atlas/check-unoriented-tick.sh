#!/bin/sh
set -eu
src=atlas/UnorientedTick.lean
mkdir -p .build
{
  cat atlas/OrderMemory.lean; sed "/^import /d" atlas/HiddenOrder.lean atlas/OrderDepth.lean atlas/AffineDepth.lean atlas/SilentCounter.lean atlas/AutonomousTick.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.UnorientedTick." $2 }' "$src"
} | cloud-lean > .build/UnorientedTick.log || { cat .build/UnorientedTick.log; exit 1; }
python3 -B models/axioms.py "$src" .build/UnorientedTick.log
