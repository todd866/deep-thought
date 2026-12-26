#!/bin/sh
set -eu
src=atlas/LockTail.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.LockTail." $2 }' "$src"
} | cloud-lean > .build/LockTail.log || { head -45 .build/LockTail.log; exit 1; }
python3 -B models/axioms.py "$src" .build/LockTail.log
