#!/bin/sh
set -eu
src=atlas/ExchangeRotor.lean
mkdir -p .build
{
  cat atlas/ExchangePulse.lean
  sed '/^import ExchangePulse$/d' "$src"
  awk '/^theorem / { print "#print axioms DeepThought.ExchangeRotor." $2 }' "$src"
} | cloud-lean > .build/ExchangeRotor.log || { head -45 .build/ExchangeRotor.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ExchangeRotor.log
