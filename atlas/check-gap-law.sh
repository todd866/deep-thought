#!/bin/sh
set -eu
src=atlas/GapLaw.lean
mkdir -p .build
{
  cat atlas/GapShift.lean
  tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.GapLaw." $2 }' "$src"
} | cloud-lean > .build/GapLaw.log || { head -45 .build/GapLaw.log; exit 1; }
python3 -B models/axioms.py "$src" .build/GapLaw.log
