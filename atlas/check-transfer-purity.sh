#!/bin/sh
set -eu
src=atlas/TransferPurity.lean
mkdir -p .build
{
  cat atlas/GraphDephase.lean
  sed '/^import /d' "$src"
  awk '/^theorem / { print "#print axioms DeepThought.TransferPurity." $2 }' "$src"
} | cloud-lean > .build/TransferPurity.log || { cat .build/TransferPurity.log; exit 1; }
python3 -B models/axioms.py "$src" .build/TransferPurity.log
