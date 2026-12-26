#!/bin/sh
set -eu
src=atlas/PulseWall.lean
mkdir -p .build
{
  cat atlas/ExchangePulse.lean
  sed '/^import ExchangePulse$/d' atlas/ExchangeRotor.lean atlas/PulseRigidity.lean
  sed '/^import ExchangeRotor$/d; /^import PulseRigidity$/d' "$src"
  awk '/^theorem / { print "#print axioms DeepThought.PulseWall." $2 }' "$src"
} | cloud-lean > .build/PulseWall.log || { head -60 .build/PulseWall.log; exit 1; }
python3 -B models/axioms.py "$src" .build/PulseWall.log
