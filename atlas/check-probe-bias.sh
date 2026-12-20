#!/bin/sh
set -eu
src=atlas/ProbeBias.lean
mkdir -p .build
{
  cat atlas/ProbeScale.lean; sed "/^import /d" atlas/ProbeBits.lean atlas/ProbeThree.lean atlas/ProbeWidth.lean atlas/ProbeCarry.lean atlas/ProbeRank.lean atlas/ProbeFrequency.lean atlas/ProbePrefix.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.ProbeBias." $2 }' "$src"
} | cloud-lean > .build/ProbeBias.log || { cat .build/ProbeBias.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ProbeBias.log
