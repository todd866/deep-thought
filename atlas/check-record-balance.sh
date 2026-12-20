#!/bin/sh
set -eu
src=atlas/RecordBalance.lean
mkdir -p .build
{
  cat atlas/RecordDivergence.lean; tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.RecordBalance." $2 }' "$src"
} | cloud-lean > .build/RecordBalance.log || { cat .build/RecordBalance.log; exit 1; }
python3 -B models/axioms.py "$src" .build/RecordBalance.log
