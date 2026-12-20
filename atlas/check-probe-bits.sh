#!/bin/sh
set -eu
src=atlas/ProbeBits.lean
mkdir -p .build
{
  cat atlas/ProbeScale.lean; sed "/^import /d" "$src"
  awk '/^theorem / { print "#print axioms DeepThought.ProbeBits." $2 }' "$src"
} | cloud-lean > .build/ProbeBits.log || { cat .build/ProbeBits.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ProbeBits.log
