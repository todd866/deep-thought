#!/bin/sh
set -eu
src=atlas/FinishTime.lean
mkdir -p .build
{
  cat atlas/EventPhase.lean
  sed '/^import /d' atlas/GoalHold.lean atlas/RecordFit.lean atlas/ResetTable.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.FinishTime." $2 }' "$src"
} | cloud-lean > .build/FinishTime.log || { cat .build/FinishTime.log; exit 1; }
python3 -B models/axioms.py "$src" .build/FinishTime.log
