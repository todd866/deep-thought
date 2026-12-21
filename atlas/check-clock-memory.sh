#!/bin/sh
set -eu
src=atlas/ClockMemory.lean
mkdir -p .build
{
  cat atlas/ClockStarts.lean
  sed '/^import /d' "$src"
  awk '/^theorem / { print "#print axioms DeepThought.ClockMemory." $2 }' "$src"
} | cloud-lean > .build/ClockMemory.log || { cat .build/ClockMemory.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ClockMemory.log
