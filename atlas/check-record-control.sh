#!/bin/sh
set -eu
src=atlas/RecordControl.lean
mkdir -p .build
{
  cat atlas/RecordDivergence.lean
  sed '/^import /d' atlas/RecordHold.lean atlas/RecordBlank.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.RecordControl." $2 }' "$src"
} | cloud-lean > .build/RecordControl.log || { tail -60 .build/RecordControl.log; exit 1; }
python3 -B models/axioms.py "$src" .build/RecordControl.log
