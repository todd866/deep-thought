#!/bin/sh
set -eu
src=atlas/RecordMix.lean
mkdir -p .build
{
  cat atlas/RecordDivergence.lean
  sed '/^import /d' atlas/CollectiveRecord.lean atlas/RecordExchange.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.RecordMix." $2 }' "$src"
} | cloud-lean > .build/RecordMix.log || { tail -60 .build/RecordMix.log; exit 1; }
python3 -B models/axioms.py "$src" .build/RecordMix.log
