#!/bin/sh
set -eu
src=atlas/RecordKnot.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.RecordKnot." $2 }' "$src"
} | cloud-lean > .build/RecordKnot.log || { head -45 .build/RecordKnot.log; exit 1; }
python3 -B models/axioms.py "$src" .build/RecordKnot.log
