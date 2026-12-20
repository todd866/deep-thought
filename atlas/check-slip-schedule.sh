#!/bin/sh
set -eu
src=atlas/SlipSchedule.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.SlipSchedule." $2 }' "$src"
} | cloud-lean > .build/SlipSchedule.log || { cat .build/SlipSchedule.log; exit 1; }
python3 -B models/axioms.py "$src" .build/SlipSchedule.log
