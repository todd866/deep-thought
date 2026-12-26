#!/bin/sh
set -eu
src=atlas/PulseEcho.lean
mkdir -p .build
{
  cat atlas/ExchangePulse.lean
  sed '/^import ExchangePulse$/d' atlas/ExchangeRotor.lean
  sed '/^import ExchangeRotor$/d' atlas/PulseWake.lean
  sed '/^import PulseWake$/d' "$src"
  awk '/^theorem / { print "#print axioms DeepThought.PulseEcho." $2 }' "$src"
} | cloud-lean > .build/PulseEcho.log || { head -70 .build/PulseEcho.log; exit 1; }
python3 -B models/axioms.py "$src" .build/PulseEcho.log
