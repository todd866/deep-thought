#!/bin/sh
set -eu
src=atlas/AnalogOverwrite.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.AnalogOverwrite." $2 }' "$src"
} | cloud-lean > .build/AnalogOverwrite.log || { head -45 .build/AnalogOverwrite.log; exit 1; }
python3 -B models/axioms.py "$src" .build/AnalogOverwrite.log
