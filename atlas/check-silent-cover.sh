#!/bin/sh
set -eu
src=atlas/SilentCover.lean
mkdir -p .build
{
  cat atlas/SilentShift.lean; tail -n +2 atlas/SilentPrecision.lean; tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.SilentCover." $2 }' "$src"
} | cloud-lean > .build/SilentCover.log || { cat .build/SilentCover.log; exit 1; }
python3 -B models/axioms.py "$src" .build/SilentCover.log
