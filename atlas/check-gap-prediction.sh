#!/bin/sh
set -eu
src=atlas/GapPrediction.lean
mkdir -p .build
{
  cat atlas/GapShift.lean
  tail -n +2 atlas/GapLaw.lean
  tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.GapPrediction." $2 }' "$src"
} | cloud-lean > .build/GapPrediction.log || { head -45 .build/GapPrediction.log; exit 1; }
python3 -B models/axioms.py "$src" .build/GapPrediction.log
