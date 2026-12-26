#!/bin/sh
set -eu
src=atlas/ArrowSlip.lean
mkdir -p .build
{
  cat atlas/ArrowRepair.lean
  tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.ArrowSlip." $2 }' "$src"
} | cloud-lean > .build/ArrowSlip.log || { head -45 .build/ArrowSlip.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ArrowSlip.log
