#!/bin/sh
set -eu
src=atlas/LockDuration.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.LockDuration." $2 }' "$src"
} | cloud-lean > .build/LockDuration.log || { head -45 .build/LockDuration.log; exit 1; }
python3 -B models/axioms.py "$src" .build/LockDuration.log
