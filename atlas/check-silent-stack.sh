#!/bin/sh
set -eu
src=atlas/SilentStack.lean
mkdir -p .build
{
  cat atlas/SilentShift.lean; tail -n +2 atlas/SilentPrecision.lean; tail -n +2 atlas/SilentCover.lean; tail -n +2 atlas/SilentMask.lean; tail -n +2 atlas/SilentBands.lean; tail -n +2 atlas/SilentGate.lean; tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.SilentStack." $2 }' "$src"
} | cloud-lean > .build/SilentStack.log || { cat .build/SilentStack.log; exit 1; }
python3 -B models/axioms.py "$src" .build/SilentStack.log
