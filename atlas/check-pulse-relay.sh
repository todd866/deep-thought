#!/bin/sh
set -eu
src=atlas/PulseRelay.lean
mkdir -p .build
{
  cat atlas/ExchangePulse.lean
  sed '/^import ExchangePulse$/d' atlas/ExchangeRotor.lean
  sed '/^import ExchangeRotor$/d' atlas/PulseWake.lean
  sed '/^import PulseWake$/d' atlas/PulseEcho.lean
  sed '/^import PulseEcho$/d' atlas/PulseDirection.lean
  sed '/^import PulseDirection$/d' atlas/PulseEnds.lean
  sed '/^import PulseEnds$/d' "$src"
  awk '/^theorem / { print "#print axioms DeepThought.PulseRelay." $2 }' "$src"
} | cloud-lean > .build/PulseRelay.log || { head -70 .build/PulseRelay.log; exit 1; }
python3 -B models/axioms.py "$src" .build/PulseRelay.log
