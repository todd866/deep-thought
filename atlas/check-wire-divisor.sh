#!/bin/sh
set -eu
src=atlas/WireDivisor.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.WireDivisor." $2 }' "$src"
} | cloud-lean > .build/WireDivisor.log || { head -60 .build/WireDivisor.log; exit 1; }
python3 -B models/axioms.py "$src" .build/WireDivisor.log
