#!/bin/sh
set -eu
src=atlas/ParityCurrent.lean
mkdir -p .build
{
  cat atlas/HiddenCurrent.lean; sed "/^import /d" "$src"
  awk '/^theorem / { print "#print axioms DeepThought.ParityCurrent." $2 }' "$src"
} | cloud-lean > .build/ParityCurrent.log || { cat .build/ParityCurrent.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ParityCurrent.log
