#!/bin/sh
set -eu
src=atlas/RecordSchedule.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.RecordSchedule." $2 }' "$src"
} | cloud-lean > .build/RecordSchedule.log || { tail -60 .build/RecordSchedule.log; exit 1; }
python3 -B models/axioms.py "$src" .build/RecordSchedule.log
