#!/bin/sh
set -eu
src=atlas/FaultTime.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.FaultTime." $2 }' "$src"
} | cloud-lean > .build/FaultTime.log || { head -45 .build/FaultTime.log; exit 1; }
python3 -B models/axioms.py "$src" .build/FaultTime.log
