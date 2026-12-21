#!/bin/sh
set -eu
src=atlas/SilentMask.lean
mkdir -p .build
{
  cat atlas/SilentShift.lean; tail -n +2 atlas/SilentPrecision.lean; tail -n +2 atlas/SilentCover.lean; tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.SilentMask." $2 }' "$src"
} | cloud-lean > .build/SilentMask.log || { cat .build/SilentMask.log; exit 1; }
python3 -B models/axioms.py "$src" .build/SilentMask.log
