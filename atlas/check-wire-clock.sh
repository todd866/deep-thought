#!/bin/sh
set -eu
src=atlas/WireClock.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.WireClock." $2 }' "$src"
} | cloud-lean > .build/WireClock.log || { head -60 .build/WireClock.log; exit 1; }
python3 -B models/axioms.py "$src" .build/WireClock.log
