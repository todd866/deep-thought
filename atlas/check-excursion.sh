#!/bin/sh
set -eu
src=atlas/Excursion.lean
mkdir -p .build
{
  cat atlas/MajorityProgram.lean
  sed "1d" atlas/AnalogProgram.lean
  sed "1d" "$src"
  awk '/^theorem / { print "#print axioms DeepThought.Excursion." $2 }' "$src"
} | cloud-lean > .build/Excursion.log || { cat .build/Excursion.log; exit 1; }
python3 -B models/axioms.py "$src" .build/Excursion.log
