#!/bin/sh
set -eu
src=atlas/PulseWake.lean
mkdir -p .build
{
  cat atlas/ExchangePulse.lean
  sed '/^import ExchangePulse$/d' atlas/ExchangeRotor.lean
  sed '/^import ExchangeRotor$/d' "$src"
  awk '/^theorem / { print "#print axioms DeepThought.PulseWake." $2 }' "$src"
} | cloud-lean > .build/PulseWake.log || { head -65 .build/PulseWake.log; exit 1; }
python3 -B models/axioms.py "$src" .build/PulseWake.log
