#!/bin/sh
set -eu
src=atlas/HiddenTicks.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.HiddenTicks." $2 }' "$src"
} | cloud-lean > .build/HiddenTicks.log || { cat .build/HiddenTicks.log; exit 1; }
python3 -B models/axioms.py "$src" .build/HiddenTicks.log
