#!/bin/sh
set -eu
src=atlas/SilentShift.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.SilentShift." $2 }' "$src"
} | cloud-lean > .build/SilentShift.log || { cat .build/SilentShift.log; exit 1; }
python3 -B models/axioms.py "$src" .build/SilentShift.log
