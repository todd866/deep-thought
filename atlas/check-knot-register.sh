#!/bin/sh
set -eu
src=atlas/KnotRegister.lean
mkdir -p .build
{
  cat atlas/RecordKnot.lean
  sed '/^import atlas.RecordKnot$/d' atlas/KnotRecovery.lean
  sed '/^import atlas.KnotRecovery$/d' "$src"
  awk '/^theorem / { print "#print axioms DeepThought.KnotRegister." $2 }' "$src"
} | cloud-lean > .build/KnotRegister.log || { head -38 .build/KnotRegister.log; exit 1; }
python3 -B models/axioms.py "$src" .build/KnotRegister.log
