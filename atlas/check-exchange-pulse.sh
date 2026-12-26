#!/bin/sh
set -eu
src=atlas/ExchangePulse.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.ExchangePulse." $2 }' "$src"
} | cloud-lean > .build/ExchangePulse.log || { head -45 .build/ExchangePulse.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ExchangePulse.log
