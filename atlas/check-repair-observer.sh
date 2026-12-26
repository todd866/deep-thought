#!/bin/sh
set -eu
src=atlas/RepairObserver.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.RepairObserver." $2 }' "$src"
} | cloud-lean > .build/RepairObserver.log || { cat .build/RepairObserver.log; exit 1; }
python3 -B models/axioms.py "$src" .build/RepairObserver.log
