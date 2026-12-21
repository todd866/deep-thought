#!/bin/sh
set -eu
src=atlas/RecordBatch.lean
mkdir -p .build
{
  cat atlas/RecordDivergence.lean
  sed '/^import /d' atlas/RecordHold.lean atlas/RecordBlank.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.RecordBatch." $2 }' "$src"
} | cloud-lean > .build/RecordBatch.log || { tail -60 .build/RecordBatch.log; exit 1; }
python3 -B models/axioms.py "$src" .build/RecordBatch.log
