#!/bin/sh
set -eu
src=atlas/MomentRecord.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.MomentRecord." $2 }' "$src"
} | cloud-lean > .build/MomentRecord.log || { cat .build/MomentRecord.log; exit 1; }
python3 -B models/axioms.py "$src" .build/MomentRecord.log
