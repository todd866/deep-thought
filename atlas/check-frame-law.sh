#!/bin/sh
# Run at the repository root, with the standard cloud-lean mathlib worker.
set -eu
src=atlas/FrameLaw.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.FrameLaw." $2 }' "$src"
} | cloud-lean > .build/FrameLaw.log || { cat .build/FrameLaw.log; exit 1; }
python3 -B models/axioms.py "$src" .build/FrameLaw.log
