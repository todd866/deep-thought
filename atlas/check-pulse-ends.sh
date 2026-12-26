#!/bin/sh
set -eu
src=atlas/PulseEnds.lean
mkdir -p .build
{
  cat atlas/ExchangePulse.lean
  sed '/^import ExchangePulse$/d' atlas/ExchangeRotor.lean
  sed '/^import ExchangeRotor$/d' atlas/PulseWake.lean
  sed '/^import PulseWake$/d' atlas/PulseEcho.lean
  sed '/^import PulseEcho$/d' atlas/PulseDirection.lean
  sed '/^import PulseDirection$/d' "$src"
  awk '/^theorem / { print "#print axioms DeepThought.PulseEnds." $2 }' "$src"
} | cloud-lean > .build/PulseEnds.log || { head -70 .build/PulseEnds.log; exit 1; }
python3 -B models/axioms.py "$src" .build/PulseEnds.log
