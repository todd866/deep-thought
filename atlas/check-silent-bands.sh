#!/bin/sh
set -eu
src=atlas/SilentBands.lean
mkdir -p .build
{
  cat atlas/SilentShift.lean; tail -n +2 atlas/SilentPrecision.lean; tail -n +2 atlas/SilentCover.lean; tail -n +2 atlas/SilentMask.lean; tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.SilentBands." $2 }' "$src"
} | cloud-lean > .build/SilentBands.log || { cat .build/SilentBands.log; exit 1; }
python3 -B models/axioms.py "$src" .build/SilentBands.log
