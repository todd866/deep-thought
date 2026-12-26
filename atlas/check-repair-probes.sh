#!/bin/sh
set -eu
src=atlas/RepairProbes.lean
mkdir -p .build
{
  cat atlas/RepairArchive.lean
  sed '/^import /d' atlas/RepairClock.lean
  sed '/^import /d' atlas/RepairEntry.lean
  sed '/^import /d' atlas/RepairAccess.lean
  sed '/^import /d' "$src"
  awk '/^theorem / { print "#print axioms DeepThought.RepairProbes." $2 }' "$src"
} | cloud-lean > .build/RepairProbes.log || { cat .build/RepairProbes.log; exit 1; }
python3 -B models/axioms.py "$src" .build/RepairProbes.log
