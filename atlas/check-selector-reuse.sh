#!/bin/sh
set -eu
src=atlas/SelectorReuse.lean
mkdir -p .build
{
  echo "import Mathlib"; sed "/^import /d" "$src"
  awk '/^theorem / { print "#print axioms DeepThought.SelectorReuse." $2 }' "$src"
} | cloud-lean > .build/SelectorReuse.log || { cat .build/SelectorReuse.log; exit 1; }
python3 -B models/axioms.py "$src" .build/SelectorReuse.log
