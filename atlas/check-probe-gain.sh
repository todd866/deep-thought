#!/bin/sh
set -eu
src=atlas/ProbeGain.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.ProbeGain." $2 }' "$src"
} | cloud-lean > .build/ProbeGain.log || { cat .build/ProbeGain.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ProbeGain.log
