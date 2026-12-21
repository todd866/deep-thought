#!/bin/sh
set -eu
src=atlas/RecordEvents.lean
mkdir -p .build
{
  cat atlas/RecordDivergence.lean
  sed '/^import /d' atlas/CollectiveRecord.lean atlas/RecordExchange.lean atlas/RecordMix.lean atlas/RecordRing.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.RecordEvents." $2 }' "$src"
} | cloud-lean > .build/RecordEvents.log || { tail -60 .build/RecordEvents.log; exit 1; }
python3 -B models/axioms.py "$src" .build/RecordEvents.log
