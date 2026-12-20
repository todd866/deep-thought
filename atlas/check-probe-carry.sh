#!/bin/sh
set -eu
src=atlas/ProbeCarry.lean
mkdir -p .build
{
  cat atlas/ProbeScale.lean; sed "/^import /d" atlas/ProbeBits.lean atlas/ProbeThree.lean atlas/ProbeWidth.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.ProbeCarry." $2 }' "$src"
} | cloud-lean > .build/ProbeCarry.log || { cat .build/ProbeCarry.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ProbeCarry.log
