#!/bin/sh
set -eu
src=atlas/SelectorRetention.lean
mkdir -p .build
{
  cat atlas/SelectorReuse.lean; sed "/^import /d" atlas/SelectorStream.lean; sed "/^import /d" "$src"
  awk '/^theorem / { print "#print axioms DeepThought.SelectorRetention." $2 }' "$src"
} | cloud-lean > .build/SelectorRetention.log || { cat .build/SelectorRetention.log; exit 1; }
python3 -B models/axioms.py "$src" .build/SelectorRetention.log
