#!/bin/sh
set -eu
src=atlas/SelectorClock.lean
mkdir -p .build
{
  cat atlas/SelectorReuse.lean; sed "/^import /d" atlas/SelectorStream.lean atlas/SelectorRetention.lean atlas/SelectorAge.lean; sed "/^import /d" "$src"
  awk '/^theorem / { print "#print axioms DeepThought.SelectorClock." $2 }' "$src"
} | cloud-lean > .build/SelectorClock.log || { cat .build/SelectorClock.log; exit 1; }
python3 -B models/axioms.py "$src" .build/SelectorClock.log
