#!/bin/sh
set -eu
src=atlas/LockMix.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.LockMix." $2 }' "$src"
} | cloud-lean > .build/LockMix.log || { head -45 .build/LockMix.log; exit 1; }
python3 -B models/axioms.py "$src" .build/LockMix.log
