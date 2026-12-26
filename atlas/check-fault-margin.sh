#!/bin/sh
set -eu
src=atlas/FaultMargin.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.FaultMargin." $2 }' "$src"
} | cloud-lean > .build/FaultMargin.log || { head -45 .build/FaultMargin.log; exit 1; }
python3 -B models/axioms.py "$src" .build/FaultMargin.log
