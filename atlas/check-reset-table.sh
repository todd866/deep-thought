#!/bin/sh
set -eu
src=atlas/ResetTable.lean
mkdir -p .build
{
  cat atlas/EventPhase.lean
  sed '/^import /d' atlas/GoalHold.lean atlas/RecordFit.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.ResetTable." $2 }' "$src"
} | cloud-lean > .build/ResetTable.log || { cat .build/ResetTable.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ResetTable.log
