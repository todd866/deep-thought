#!/bin/sh
set -eu
src=atlas/LockFrame.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.LockFrame." $2 }' "$src"
} | cloud-lean > .build/LockFrame.log || { head -45 .build/LockFrame.log; exit 1; }
python3 -B models/axioms.py "$src" .build/LockFrame.log
