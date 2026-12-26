#!/bin/sh
set -eu
src=atlas/PulseSpeed.lean
mkdir -p .build
{
  cat atlas/ExchangePulse.lean
  sed '/^import ExchangePulse$/d' atlas/ExchangeRotor.lean
  sed '/^import ExchangeRotor$/d' atlas/PulseWake.lean
  sed '/^import PulseWake$/d' atlas/PulseEcho.lean
  sed '/^import PulseEcho$/d' atlas/PulseDirection.lean
  sed '/^import PulseDirection$/d' atlas/PulseEnds.lean
  sed '/^import PulseEnds$/d' atlas/PulseRelay.lean
  sed '/^import PulseRelay$/d' "$src"
  awk '/^theorem / { print "#print axioms DeepThought.PulseSpeed." $2 }' "$src"
} | cloud-lean > .build/PulseSpeed.log || { head -70 .build/PulseSpeed.log; exit 1; }
python3 -B models/axioms.py "$src" .build/PulseSpeed.log
