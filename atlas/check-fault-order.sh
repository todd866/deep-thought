#!/bin/sh
set -eu
src=atlas/FaultOrder.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.FaultOrder." $2 }' "$src"
} | cloud-lean > .build/FaultOrder.log || { head -45 .build/FaultOrder.log; exit 1; }
python3 -B models/axioms.py "$src" .build/FaultOrder.log
