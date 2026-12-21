#!/bin/sh
set -eu
src=atlas/AnalogProgram.lean
mkdir -p .build
{
  cat atlas/MajorityProgram.lean
  sed "1d" "$src"
  awk '/^theorem / { print "#print axioms DeepThought.AnalogProgram." $2 }' "$src"
} | cloud-lean > .build/AnalogProgram.log || { cat .build/AnalogProgram.log; exit 1; }
python3 -B models/axioms.py "$src" .build/AnalogProgram.log
