#!/bin/sh
set -eu
src=atlas/HarmonicSlack.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.HarmonicSlack." $2 }' "$src"
} | cloud-lean > .build/HarmonicSlack.log || { cat .build/HarmonicSlack.log; exit 1; }
python3 -B models/axioms.py "$src" .build/HarmonicSlack.log
