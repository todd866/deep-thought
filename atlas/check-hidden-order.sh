#!/bin/sh
set -eu
src=atlas/HiddenOrder.lean
mkdir -p .build
{
  cat atlas/OrderMemory.lean; sed "/^import /d" "$src"
  awk '/^theorem / { print "#print axioms DeepThought.HiddenOrder." $2 }' "$src"
} | cloud-lean > .build/HiddenOrder.log || { cat .build/HiddenOrder.log; exit 1; }
python3 -B models/axioms.py "$src" .build/HiddenOrder.log
