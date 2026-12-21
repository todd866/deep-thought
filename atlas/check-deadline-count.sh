#!/bin/sh
set -eu
src=atlas/DeadlineCount.lean
mkdir -p .build
{
  cat atlas/RecordSchedule.lean
  sed '/^import /d' "$src"
  awk '/^theorem / { print "#print axioms DeepThought.DeadlineCount." $2 }' "$src"
} | cloud-lean > .build/DeadlineCount.log || { tail -60 .build/DeadlineCount.log; exit 1; }
python3 -B models/axioms.py "$src" .build/DeadlineCount.log
