#!/bin/sh
set -eu
src=atlas/TritInduction.lean
mkdir -p .build
{
  cat atlas/TritRelay.lean
  tail -n +2 atlas/DriftingRecord.lean
  tail -n +3 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.TritInduction." $2 }' "$src"
} | cloud-lean > .build/TritInduction.log || { cat .build/TritInduction.log; exit 1; }
python3 -B models/axioms.py "$src" .build/TritInduction.log
