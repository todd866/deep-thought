#!/bin/sh
set -eu
src=atlas/ArrowSparse.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.ArrowSparse." $2 }' "$src"
} | cloud-lean > .build/ArrowSparse.log || { head -45 .build/ArrowSparse.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ArrowSparse.log
