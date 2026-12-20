#!/bin/sh
set -eu
src=atlas/GainTrace.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.GainTrace." $2 }' "$src"
} | cloud-lean > .build/GainTrace.log || { cat .build/GainTrace.log; exit 1; }
python3 -B models/axioms.py "$src" .build/GainTrace.log
