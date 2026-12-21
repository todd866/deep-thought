#!/bin/sh
set -eu
src=atlas/RecordBudget.lean
mkdir -p .build
{
  cat atlas/RecordDivergence.lean
  sed '/^import /d' atlas/CollectiveRecord.lean atlas/RecordExchange.lean atlas/RecordMix.lean atlas/RecordRing.lean atlas/RecordEvents.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.RecordBudget." $2 }' "$src"
} | cloud-lean > .build/RecordBudget.log || { tail -60 .build/RecordBudget.log; exit 1; }
python3 -B models/axioms.py "$src" .build/RecordBudget.log
