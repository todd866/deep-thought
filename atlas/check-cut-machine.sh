#!/bin/sh
set -eu
src=atlas/CutMachine.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.CutMachine." $2 }' "$src"
} | cloud-lean > .build/CutMachine.log || { head -45 .build/CutMachine.log; exit 1; }
python3 -B models/axioms.py "$src" .build/CutMachine.log
