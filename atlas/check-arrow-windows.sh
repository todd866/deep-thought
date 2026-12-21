#!/bin/sh
set -eu
src=atlas/ArrowWindows.lean
mkdir -p .build
{
  cat atlas/LagWindow.lean
  sed '/^import /d' "$src"
  awk '/^theorem / { print "#print axioms DeepThought.ArrowWindows." $2 }' "$src"
} | cloud-lean > .build/ArrowWindows.log || { cat .build/ArrowWindows.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ArrowWindows.log
