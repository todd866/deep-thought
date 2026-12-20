#!/bin/sh
set -eu
src=atlas/MomentSearch.lean
mkdir -p .build
{
  cat atlas/MomentRecord.lean; sed "/^import /d" atlas/MomentShift.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.MomentSearch." $2 }' "$src"
} | cloud-lean > .build/MomentSearch.log || { cat .build/MomentSearch.log; exit 1; }
python3 -B models/axioms.py "$src" .build/MomentSearch.log
