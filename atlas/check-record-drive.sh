#!/bin/sh
set -eu
src=atlas/RecordDrive.lean
mkdir -p .build
{
  cat atlas/RecordDivergence.lean
  sed '/^import /d' atlas/CollectiveRecord.lean atlas/RecordExchange.lean atlas/RecordMix.lean atlas/RecordRing.lean atlas/PeriodLimit.lean atlas/FiniteObserver.lean atlas/MemoryClock.lean atlas/BlockMemory.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.RecordDrive." $2 }' "$src"
} | cloud-lean > .build/RecordDrive.log || { tail -60 .build/RecordDrive.log; exit 1; }
python3 -B models/axioms.py "$src" .build/RecordDrive.log
