#!/bin/sh
set -eu
src=atlas/ReferenceSchedule.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.ReferenceSchedule." $2 }' "$src"
} | cloud-lean > .build/ReferenceSchedule.log || { head -45 .build/ReferenceSchedule.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ReferenceSchedule.log
