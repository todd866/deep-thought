#!/bin/sh
set -eu
src=atlas/RepairArchive.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.RepairArchive." $2 }' "$src"
} | cloud-lean > .build/RepairArchive.log || { cat .build/RepairArchive.log; exit 1; }
python3 -B models/axioms.py "$src" .build/RepairArchive.log
