#!/bin/sh
set -eu
src=atlas/EventBalance.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.EventBalance." $2 }' "$src"
} | cloud-lean > .build/EventBalance.log || { cat .build/EventBalance.log; exit 1; }
python3 -B models/axioms.py "$src" .build/EventBalance.log
