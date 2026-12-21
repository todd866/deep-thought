#!/bin/sh
set -eu
src=atlas/RecordTransfer.lean
mkdir -p .build
{
  cat atlas/RecordDivergence.lean
  sed '/^import /d' "$src"
  awk '/^theorem / { print "#print axioms DeepThought.RecordTransfer." $2 }' "$src"
} | cloud-lean > .build/RecordTransfer.log || { tail -60 .build/RecordTransfer.log; exit 1; }
python3 -B models/axioms.py "$src" .build/RecordTransfer.log
