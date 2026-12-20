#!/bin/sh
set -eu
src=atlas/CommonCut.lean
mkdir -p .build
{
  cat atlas/ScalarReturn.lean; tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.CommonCut." $2 }' "$src"
} | cloud-lean > .build/CommonCut.log || { cat .build/CommonCut.log; exit 1; }
python3 -B models/axioms.py "$src" .build/CommonCut.log
