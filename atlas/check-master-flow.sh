#!/bin/sh
set -eu
src=atlas/MasterFlow.lean
mkdir -p .build
{
  cat atlas/GraphDephase.lean
  sed '/^import /d' atlas/TransferPurity.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.MasterFlow." $2 }' "$src"
} | cloud-lean > .build/MasterFlow.log || { cat .build/MasterFlow.log; exit 1; }
python3 -B models/axioms.py "$src" .build/MasterFlow.log
