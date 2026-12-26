#!/bin/sh
set -eu
src=atlas/GapArrow.lean
mkdir -p .build
{
  cat atlas/GapShift.lean
  tail -n +2 atlas/GapLaw.lean
  tail -n +2 atlas/GapPrediction.lean
  tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.GapArrow." $2 }' "$src"
} | cloud-lean > .build/GapArrow.log || { head -45 .build/GapArrow.log; exit 1; }
python3 -B models/axioms.py "$src" .build/GapArrow.log
