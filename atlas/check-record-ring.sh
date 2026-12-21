#!/bin/sh
set -eu
src=atlas/RecordRing.lean
mkdir -p .build
{
  cat atlas/RecordDivergence.lean
  sed '/^import /d' atlas/CollectiveRecord.lean atlas/RecordExchange.lean atlas/RecordMix.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.RecordRing." $2 }' "$src"
} | cloud-lean > .build/RecordRing.log || { tail -60 .build/RecordRing.log; exit 1; }
python3 -B models/axioms.py "$src" .build/RecordRing.log
