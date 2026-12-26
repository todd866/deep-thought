#!/bin/sh
set -eu
src=atlas/VerdictDepth.lean
mkdir -p .build
{
  cat atlas/FirstVerdict.lean
  sed '/^import /d' "$src"
  awk '/^theorem / { print "#print axioms DeepThought.VerdictDepth." $2 }' "$src"
} | cloud-lean > .build/VerdictDepth.log || { cat .build/VerdictDepth.log; exit 1; }
python3 -B models/axioms.py "$src" .build/VerdictDepth.log
