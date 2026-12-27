#!/bin/sh
set -eu
src=atlas/FairOrder.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.FairOrder." $2 }' "$src"
} | cloud-lean > .build/FairOrder.log || { head -70 .build/FairOrder.log; exit 1; }
python3 -B models/axioms.py "$src" .build/FairOrder.log
