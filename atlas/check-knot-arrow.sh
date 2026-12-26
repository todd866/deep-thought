#!/bin/sh
set -eu
src=atlas/KnotArrow.lean
mkdir -p .build
{
  cat atlas/RecordKnot.lean
  sed '/^import atlas.RecordKnot$/d' atlas/KnotRecovery.lean
  sed '/^import atlas.KnotRecovery$/d' atlas/KnotRegister.lean
  sed '/^import atlas.KnotRegister$/d' atlas/KnotWindow.lean
  sed '/^import atlas.KnotWindow$/d' atlas/KnotSchedule.lean
  sed '/^import atlas.KnotSchedule$/d' "$src"
  awk '/^theorem / { print "#print axioms DeepThought.KnotArrow." $2 }' "$src"
} | cloud-lean > .build/KnotArrow.log || { head -55 .build/KnotArrow.log; exit 1; }
python3 -B models/axioms.py "$src" .build/KnotArrow.log
