#!/bin/sh
set -eu
src=atlas/PairLaw.lean
mkdir -p .build
{
  cat atlas/MajorityProgram.lean
  sed "1d" atlas/AnalogProgram.lean
  sed "1d" atlas/Excursion.lean
  sed "1d" "$src"
  awk '/^theorem / { print "#print axioms DeepThought.PairLaw." $2 }' "$src"
} | cloud-lean > .build/PairLaw.log || { cat .build/PairLaw.log; exit 1; }
python3 -B models/axioms.py "$src" .build/PairLaw.log
