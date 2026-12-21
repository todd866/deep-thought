#!/bin/sh
set -eu
src=atlas/ClockGate.lean
mkdir -p .build
{
  cat atlas/ClockStarts.lean
  sed '/^import /d' atlas/ClockMemory.lean
  sed '/^import /d' "$src"
  awk '/^theorem / { print "#print axioms DeepThought.ClockGate." $2 }' "$src"
} | cloud-lean > .build/ClockGate.log || { cat .build/ClockGate.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ClockGate.log
