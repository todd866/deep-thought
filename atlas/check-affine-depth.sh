#!/bin/sh
set -eu
src=atlas/AffineDepth.lean
mkdir -p .build
{
  cat atlas/OrderMemory.lean; sed "/^import /d" atlas/HiddenOrder.lean atlas/OrderDepth.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.AffineDepth." $2 }' "$src"
} | cloud-lean > .build/AffineDepth.log || { cat .build/AffineDepth.log; exit 1; }
python3 -B models/axioms.py "$src" .build/AffineDepth.log
