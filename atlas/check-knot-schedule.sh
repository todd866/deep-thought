#!/bin/sh
set -eu
src=atlas/KnotSchedule.lean
mkdir -p .build
{
  cat atlas/RecordKnot.lean
  sed '/^import atlas.RecordKnot$/d' atlas/KnotRecovery.lean
  sed '/^import atlas.KnotRecovery$/d' atlas/KnotRegister.lean
  sed '/^import atlas.KnotRegister$/d' atlas/KnotWindow.lean
  sed '/^import atlas.KnotWindow$/d' "$src"
  awk '/^theorem / { print "#print axioms DeepThought.KnotSchedule." $2 }' "$src"
} | cloud-lean > .build/KnotSchedule.log || { head -55 .build/KnotSchedule.log; exit 1; }
python3 -B models/axioms.py "$src" .build/KnotSchedule.log
