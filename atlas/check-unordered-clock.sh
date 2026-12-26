#!/bin/sh
set -eu
src=atlas/UnorderedClock.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.UnorderedClock." $2 }' "$src"
} | cloud-lean > .build/UnorderedClock.log || { head -45 .build/UnorderedClock.log; exit 1; }
python3 -B models/axioms.py "$src" .build/UnorderedClock.log
