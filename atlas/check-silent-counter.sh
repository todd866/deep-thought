#!/bin/sh
set -eu
src=atlas/SilentCounter.lean
mkdir -p .build
{
  cat atlas/OrderMemory.lean; sed "/^import /d" atlas/HiddenOrder.lean atlas/OrderDepth.lean atlas/AffineDepth.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.SilentCounter." $2 }' "$src"
} | cloud-lean > .build/SilentCounter.log || { cat .build/SilentCounter.log; exit 1; }
python3 -B models/axioms.py "$src" .build/SilentCounter.log
