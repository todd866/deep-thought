#!/bin/sh
set -eu
src=atlas/ProbePrefix.lean
mkdir -p .build
{
  cat atlas/ProbeScale.lean; sed "/^import /d" atlas/ProbeBits.lean atlas/ProbeThree.lean atlas/ProbeWidth.lean atlas/ProbeCarry.lean atlas/ProbeRank.lean atlas/ProbeFrequency.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.ProbePrefix." $2 }' "$src"
} | cloud-lean > .build/ProbePrefix.log || { cat .build/ProbePrefix.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ProbePrefix.log
