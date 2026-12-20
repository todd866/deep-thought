#!/bin/sh
set -eu
src=atlas/RecordDivergence.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.RecordDivergence." $2 }' "$src"
} | cloud-lean > .build/RecordDivergence.log || { cat .build/RecordDivergence.log; exit 1; }
python3 -B models/axioms.py "$src" .build/RecordDivergence.log
