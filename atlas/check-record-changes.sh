#!/bin/sh
set -eu
src=atlas/RecordChanges.lean
mkdir -p .build
{
  cat atlas/RecordSchedule.lean
  sed '/^import /d' atlas/DeadlineCount.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.RecordChanges." $2 }' "$src"
} | cloud-lean > .build/RecordChanges.log || { tail -60 .build/RecordChanges.log; exit 1; }
python3 -B models/axioms.py "$src" .build/RecordChanges.log
