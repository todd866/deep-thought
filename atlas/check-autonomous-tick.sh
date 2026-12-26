#!/bin/sh
set -eu
src=atlas/AutonomousTick.lean
mkdir -p .build
{
  cat atlas/OrderMemory.lean; sed "/^import /d" atlas/HiddenOrder.lean atlas/OrderDepth.lean atlas/AffineDepth.lean atlas/SilentCounter.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.AutonomousTick." $2 }' "$src"
} | cloud-lean > .build/AutonomousTick.log || { cat .build/AutonomousTick.log; exit 1; }
python3 -B models/axioms.py "$src" .build/AutonomousTick.log
