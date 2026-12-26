#!/bin/sh
set -eu
src=atlas/SharedArrow.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.SharedArrow." $2 }' "$src"
} | cloud-lean > .build/SharedArrow.log || { head -45 .build/SharedArrow.log; exit 1; }
python3 -B models/axioms.py "$src" .build/SharedArrow.log
