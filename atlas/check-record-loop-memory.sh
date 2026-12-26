#!/bin/sh
set -eu
src=atlas/RecordLoopMemory.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.RecordLoopMemory." $2 }' "$src"
} | cloud-lean > .build/RecordLoopMemory.log || { head -45 .build/RecordLoopMemory.log; exit 1; }
python3 -B models/axioms.py "$src" .build/RecordLoopMemory.log
