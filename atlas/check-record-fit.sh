#!/bin/sh
set -eu
src=atlas/RecordFit.lean
mkdir -p .build
{
  cat atlas/EventPhase.lean
  sed '/^import /d' "$src"
  awk '/^theorem / { print "#print axioms DeepThought.RecordFit." $2 }' "$src"
} | cloud-lean > .build/RecordFit.log || { cat .build/RecordFit.log; exit 1; }
python3 -B models/axioms.py "$src" .build/RecordFit.log
