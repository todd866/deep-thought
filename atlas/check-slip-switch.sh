#!/bin/sh
set -eu
src=atlas/SlipSwitch.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.SlipSwitch." $2 }' "$src"
} | cloud-lean > .build/SlipSwitch.log || { cat .build/SlipSwitch.log; exit 1; }
python3 -B models/axioms.py "$src" .build/SlipSwitch.log
