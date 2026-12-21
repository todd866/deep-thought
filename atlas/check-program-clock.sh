#!/bin/sh
set -eu
src=atlas/ProgramClock.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.ProgramClock." $2 }' "$src"
} | cloud-lean > .build/ProgramClock.log || { tail -60 .build/ProgramClock.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ProgramClock.log
