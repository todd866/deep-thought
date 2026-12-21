#!/bin/sh
set -eu
src=atlas/RecordBlank.lean
mkdir -p .build
{
  cat atlas/RecordDivergence.lean
  sed '/^import /d' atlas/RecordHold.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.RecordBlank." $2 }' "$src"
} | cloud-lean > .build/RecordBlank.log || { tail -60 .build/RecordBlank.log; exit 1; }
python3 -B models/axioms.py "$src" .build/RecordBlank.log
