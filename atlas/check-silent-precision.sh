#!/bin/sh
set -eu
src=atlas/SilentPrecision.lean
mkdir -p .build
{
  cat atlas/SilentShift.lean; tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.SilentPrecision." $2 }' "$src"
} | cloud-lean > .build/SilentPrecision.log || { cat .build/SilentPrecision.log; exit 1; }
python3 -B models/axioms.py "$src" .build/SilentPrecision.log
