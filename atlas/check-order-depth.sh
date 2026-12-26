#!/bin/sh
set -eu
src=atlas/OrderDepth.lean
mkdir -p .build
{
  cat atlas/OrderMemory.lean; sed "/^import /d" atlas/HiddenOrder.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.OrderDepth." $2 }' "$src"
} | cloud-lean > .build/OrderDepth.log || { cat .build/OrderDepth.log; exit 1; }
python3 -B models/axioms.py "$src" .build/OrderDepth.log
