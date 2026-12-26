#!/bin/sh
set -eu
src=atlas/BlankRecurrence.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.BlankRecurrence." $2 }' "$src"
} | cloud-lean > .build/BlankRecurrence.log || { head -45 .build/BlankRecurrence.log; exit 1; }
python3 -B models/axioms.py "$src" .build/BlankRecurrence.log
