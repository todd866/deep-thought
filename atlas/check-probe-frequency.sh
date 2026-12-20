#!/bin/sh
set -eu
src=atlas/ProbeFrequency.lean
mkdir -p .build
{
  cat atlas/ProbeScale.lean; sed "/^import /d" atlas/ProbeBits.lean atlas/ProbeThree.lean atlas/ProbeWidth.lean atlas/ProbeCarry.lean atlas/ProbeRank.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.ProbeFrequency." $2 }' "$src"
} | cloud-lean > .build/ProbeFrequency.log || { cat .build/ProbeFrequency.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ProbeFrequency.log
