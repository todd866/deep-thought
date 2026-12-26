#!/bin/sh
set -eu
src=atlas/FaultClock.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.FaultClock." $2 }' "$src"
} | cloud-lean > .build/FaultClock.log || { head -45 .build/FaultClock.log; exit 1; }
python3 -B models/axioms.py "$src" .build/FaultClock.log
