#!/bin/sh
set -eu
src=atlas/RecordHold.lean
mkdir -p .build
{
  cat atlas/RecordDivergence.lean
  sed '/^import /d' "$src"
  awk '/^theorem / { print "#print axioms DeepThought.RecordHold." $2 }' "$src"
} | cloud-lean > .build/RecordHold.log || { tail -60 .build/RecordHold.log; exit 1; }
python3 -B models/axioms.py "$src" .build/RecordHold.log
