#!/bin/sh
set -eu
src=atlas/ProbeThree.lean
mkdir -p .build
{
  cat atlas/ProbeScale.lean; sed "/^import /d" atlas/ProbeBits.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.ProbeThree." $2 }' "$src"
} | cloud-lean > .build/ProbeThree.log || { cat .build/ProbeThree.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ProbeThree.log
