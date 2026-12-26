#!/bin/sh
set -eu
src=atlas/CutSurvival.lean
mkdir -p .build
{
  cat atlas/CutMachine.lean
  sed '/^import atlas.CutMachine$/d' "$src"
  awk '/^theorem / { print "#print axioms DeepThought.CutSurvival." $2 }' "$src"
} | cloud-lean > .build/CutSurvival.log || { head -55 .build/CutSurvival.log; exit 1; }
python3 -B models/axioms.py "$src" .build/CutSurvival.log
