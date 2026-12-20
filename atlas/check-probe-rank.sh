#!/bin/sh
set -eu
src=atlas/ProbeRank.lean
mkdir -p .build
{
  cat atlas/ProbeScale.lean; sed "/^import /d" atlas/ProbeBits.lean atlas/ProbeThree.lean atlas/ProbeWidth.lean atlas/ProbeCarry.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.ProbeRank." $2 }' "$src"
} | cloud-lean > .build/ProbeRank.log || { cat .build/ProbeRank.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ProbeRank.log
