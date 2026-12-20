#!/bin/sh
set -eu
src=atlas/MomentShift.lean
mkdir -p .build
{
  cat atlas/MomentRecord.lean; sed "/^import /d" "$src"
  awk '/^theorem / { print "#print axioms DeepThought.MomentShift." $2 }' "$src"
} | cloud-lean > .build/MomentShift.log || { cat .build/MomentShift.log; exit 1; }
python3 -B models/axioms.py "$src" .build/MomentShift.log
