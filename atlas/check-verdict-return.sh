#!/bin/sh
set -eu
src=atlas/VerdictReturn.lean
mkdir -p .build
{
  cat atlas/FirstVerdict.lean
  sed '/^import /d' atlas/VerdictDepth.lean
  sed '/^import /d' "$src"
  awk '/^theorem / { print "#print axioms DeepThought.VerdictReturn." $2 }' "$src"
} | cloud-lean > .build/VerdictReturn.log || { cat .build/VerdictReturn.log; exit 1; }
python3 -B models/axioms.py "$src" .build/VerdictReturn.log
