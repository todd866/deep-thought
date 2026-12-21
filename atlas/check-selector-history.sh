#!/bin/sh
set -eu
src=atlas/SelectorHistory.lean
mkdir -p .build
{
  echo "import Mathlib"; sed "/^import /d" "$src"
  awk '/^theorem / { print "#print axioms DeepThought.SelectorHistory." $2 }' "$src"
} | cloud-lean > .build/SelectorHistory.log || { cat .build/SelectorHistory.log; exit 1; }
python3 -B models/axioms.py "$src" .build/SelectorHistory.log
