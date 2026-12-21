#!/bin/sh
set -eu
src=atlas/SelectorLimit.lean
mkdir -p .build
{
  cat atlas/SelectorReuse.lean; sed "/^import /d" atlas/SelectorStream.lean atlas/SelectorRetention.lean atlas/SelectorAge.lean atlas/SelectorClock.lean atlas/SelectorSkip.lean; sed "/^import /d" "$src"
  awk '/^theorem / { print "#print axioms DeepThought.SelectorLimit." $2 }' "$src"
} | cloud-lean > .build/SelectorLimit.log || { cat .build/SelectorLimit.log; exit 1; }
python3 -B models/axioms.py "$src" .build/SelectorLimit.log
