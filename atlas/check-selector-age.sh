#!/bin/sh
set -eu
src=atlas/SelectorAge.lean
mkdir -p .build
{
  cat atlas/SelectorReuse.lean; sed "/^import /d" atlas/SelectorStream.lean atlas/SelectorRetention.lean; sed "/^import /d" "$src"
  awk '/^theorem / { print "#print axioms DeepThought.SelectorAge." $2 }' "$src"
} | cloud-lean > .build/SelectorAge.log || { cat .build/SelectorAge.log; exit 1; }
python3 -B models/axioms.py "$src" .build/SelectorAge.log
