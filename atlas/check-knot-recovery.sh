#!/bin/sh
set -eu
src=atlas/KnotRecovery.lean
mkdir -p .build
{
  cat atlas/RecordKnot.lean
  sed '/^import atlas.RecordKnot$/d' "$src"
  awk '/^theorem / { print "#print axioms DeepThought.KnotRecovery." $2 }' "$src"
} | cloud-lean > .build/KnotRecovery.log || { head -42 .build/KnotRecovery.log; exit 1; }
python3 -B models/axioms.py "$src" .build/KnotRecovery.log
