#!/bin/sh
set -eu
src=atlas/ParityArrow.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.ParityArrow." $2 }' "$src"
} | cloud-lean > .build/ParityArrow.log || { head -45 .build/ParityArrow.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ParityArrow.log
