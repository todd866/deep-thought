#!/bin/sh
set -eu
src=atlas/SlipGate.lean
mkdir -p .build
{
  cat atlas/SlipSwitch.lean; tail -n +2 atlas/SlipLift.lean; tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.SlipGate." $2 }' "$src"
} | cloud-lean > .build/SlipGate.log || { cat .build/SlipGate.log; exit 1; }
python3 -B models/axioms.py "$src" .build/SlipGate.log
