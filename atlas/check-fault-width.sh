#!/bin/sh
set -eu
src=atlas/FaultWidth.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.FaultWidth." $2 }' "$src"
} | cloud-lean > .build/FaultWidth.log || { head -45 .build/FaultWidth.log; exit 1; }
python3 -B models/axioms.py "$src" .build/FaultWidth.log
