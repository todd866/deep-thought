#!/bin/sh
set -eu
src=atlas/ArrowCommit.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.ArrowCommit." $2 }' "$src"
} | cloud-lean > .build/ArrowCommit.log || { head -45 .build/ArrowCommit.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ArrowCommit.log
