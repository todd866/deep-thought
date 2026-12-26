#!/bin/sh
set -eu
src=atlas/RepairClock.lean
mkdir -p .build
{
  cat atlas/RepairArchive.lean
  sed '/^import /d' "$src"
  awk '/^theorem / { print "#print axioms DeepThought.RepairClock." $2 }' "$src"
} | cloud-lean > .build/RepairClock.log || { cat .build/RepairClock.log; exit 1; }
python3 -B models/axioms.py "$src" .build/RepairClock.log
