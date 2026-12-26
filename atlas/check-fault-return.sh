#!/bin/sh
set -eu
src=atlas/FaultReturn.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.FaultReturn." $2 }' "$src"
} | cloud-lean > .build/FaultReturn.log || { head -45 .build/FaultReturn.log; exit 1; }
python3 -B models/axioms.py "$src" .build/FaultReturn.log
