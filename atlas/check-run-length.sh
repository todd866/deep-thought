#!/bin/sh
set -eu
src=atlas/RunLength.lean
mkdir -p .build
{
  cat atlas/MajorityProgram.lean
  sed "1d" atlas/AnalogProgram.lean
  sed "1d" "$src"
  awk '/^theorem / { print "#print axioms DeepThought.RunLength." $2 }' "$src"
} | cloud-lean > .build/RunLength.log || { cat .build/RunLength.log; exit 1; }
python3 -B models/axioms.py "$src" .build/RunLength.log
