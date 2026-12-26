#!/bin/sh
set -eu
src=atlas/RepairEntry.lean
mkdir -p .build
{
  cat atlas/RepairArchive.lean
  sed '/^import /d' atlas/RepairClock.lean
  sed '/^import /d' "$src"
  awk '/^theorem / { print "#print axioms DeepThought.RepairEntry." $2 }' "$src"
} | cloud-lean > .build/RepairEntry.log || { cat .build/RepairEntry.log; exit 1; }
python3 -B models/axioms.py "$src" .build/RepairEntry.log
