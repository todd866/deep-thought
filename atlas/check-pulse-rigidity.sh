#!/bin/sh
set -eu
src=atlas/PulseRigidity.lean
mkdir -p .build
{
  cat atlas/ExchangePulse.lean
  sed '/^import ExchangePulse$/d' "$src"
  awk '/^theorem / { print "#print axioms DeepThought.PulseRigidity." $2 }' "$src"
} | cloud-lean > .build/PulseRigidity.log || { head -45 .build/PulseRigidity.log; exit 1; }
python3 -B models/axioms.py "$src" .build/PulseRigidity.log
