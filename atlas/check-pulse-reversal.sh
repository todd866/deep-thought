#!/bin/sh
set -eu
src=atlas/PulseReversal.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.PulseReversal." $2 }' "$src"
} | cloud-lean > .build/PulseReversal.log || { head -45 .build/PulseReversal.log; exit 1; }
python3 -B models/axioms.py "$src" .build/PulseReversal.log
