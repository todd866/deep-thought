#!/bin/sh
set -eu
src=atlas/MajorityProgram.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.MajorityProgram." $2 }' "$src"
} | cloud-lean > .build/MajorityProgram.log || { cat .build/MajorityProgram.log; exit 1; }
python3 -B models/axioms.py "$src" .build/MajorityProgram.log
