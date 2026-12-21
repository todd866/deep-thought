#!/bin/sh
set -eu
src=atlas/HalfTurn.lean
mkdir -p .build
{
  cat atlas/MajorityProgram.lean
  sed "1d" atlas/AnalogProgram.lean
  sed "1d" atlas/RunLength.lean
  sed "1d" "$src"
  awk '/^theorem / { print "#print axioms DeepThought.HalfTurn." $2 }' "$src"
} | cloud-lean > .build/HalfTurn.log || { cat .build/HalfTurn.log; exit 1; }
python3 -B models/axioms.py "$src" .build/HalfTurn.log
