#!/bin/sh
set -eu
src=atlas/ProbeWidth.lean
mkdir -p .build
{
  cat atlas/ProbeScale.lean; sed "/^import /d" atlas/ProbeBits.lean atlas/ProbeThree.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.ProbeWidth." $2 }' "$src"
} | cloud-lean > .build/ProbeWidth.log || { cat .build/ProbeWidth.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ProbeWidth.log
