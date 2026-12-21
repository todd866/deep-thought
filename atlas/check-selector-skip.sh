#!/bin/sh
set -eu
src=atlas/SelectorSkip.lean
mkdir -p .build
{
  cat atlas/SelectorReuse.lean; sed "/^import /d" atlas/SelectorStream.lean atlas/SelectorRetention.lean atlas/SelectorAge.lean atlas/SelectorClock.lean; sed "/^import /d" "$src"
  awk '/^theorem / { print "#print axioms DeepThought.SelectorSkip." $2 }' "$src"
} | cloud-lean > .build/SelectorSkip.log || { cat .build/SelectorSkip.log; exit 1; }
python3 -B models/axioms.py "$src" .build/SelectorSkip.log
