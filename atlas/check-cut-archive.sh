#!/bin/sh
set -eu
src=atlas/CutArchive.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.CutArchive." $2 }' "$src"
} | cloud-lean > .build/CutArchive.log || { head -45 .build/CutArchive.log; exit 1; }
python3 -B models/axioms.py "$src" .build/CutArchive.log
