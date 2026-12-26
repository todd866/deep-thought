#!/bin/sh
set -eu
src=atlas/TwoMarks.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.TwoMarks." $2 }' "$src"
} | cloud-lean > .build/TwoMarks.log || { cat .build/TwoMarks.log; exit 1; }
python3 -B models/axioms.py "$src" .build/TwoMarks.log
