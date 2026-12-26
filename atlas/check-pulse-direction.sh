#!/bin/sh
set -eu
src=atlas/PulseDirection.lean
mkdir -p .build
{
  cat atlas/ExchangePulse.lean
  sed '/^import ExchangePulse$/d' atlas/ExchangeRotor.lean
  sed '/^import ExchangeRotor$/d' atlas/PulseWake.lean
  sed '/^import PulseWake$/d' atlas/PulseEcho.lean
  sed '/^import PulseEcho$/d' "$src"
  awk '/^theorem / { print "#print axioms DeepThought.PulseDirection." $2 }' "$src"
} | cloud-lean > .build/PulseDirection.log || { head -70 .build/PulseDirection.log; exit 1; }
python3 -B models/axioms.py "$src" .build/PulseDirection.log
