#!/bin/sh
set -eu
src=atlas/FaultStop.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.FaultStop." $2 }' "$src"
} | cloud-lean > .build/FaultStop.log || { head -45 .build/FaultStop.log; exit 1; }
python3 -B models/axioms.py "$src" .build/FaultStop.log
