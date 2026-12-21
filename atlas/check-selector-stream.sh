#!/bin/sh
set -eu
src=atlas/SelectorStream.lean
mkdir -p .build
{
  cat atlas/SelectorReuse.lean; sed "/^import /d" "$src"
  awk '/^theorem / { print "#print axioms DeepThought.SelectorStream." $2 }' "$src"
} | cloud-lean > .build/SelectorStream.log || { cat .build/SelectorStream.log; exit 1; }
python3 -B models/axioms.py "$src" .build/SelectorStream.log
