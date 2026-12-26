#!/bin/sh
set -eu
src=atlas/RepairAccess.lean
mkdir -p .build
{
  cat atlas/RepairArchive.lean
  sed '/^import /d' atlas/RepairClock.lean
  sed '/^import /d' atlas/RepairEntry.lean
  sed '/^import /d' "$src"
  awk '/^theorem / { print "#print axioms DeepThought.RepairAccess." $2 }' "$src"
} | cloud-lean > .build/RepairAccess.log || { cat .build/RepairAccess.log; exit 1; }
python3 -B models/axioms.py "$src" .build/RepairAccess.log
