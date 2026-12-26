#!/bin/sh
set -eu
src=atlas/KnotWindow.lean
mkdir -p .build
{
  cat atlas/RecordKnot.lean
  sed '/^import atlas.RecordKnot$/d' atlas/KnotRecovery.lean
  sed '/^import atlas.KnotRecovery$/d' atlas/KnotRegister.lean
  sed '/^import atlas.KnotRegister$/d' "$src"
  awk '/^theorem / { print "#print axioms DeepThought.KnotWindow." $2 }' "$src"
} | cloud-lean > .build/KnotWindow.log || { head -55 .build/KnotWindow.log; exit 1; }
python3 -B models/axioms.py "$src" .build/KnotWindow.log
