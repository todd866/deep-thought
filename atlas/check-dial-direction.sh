#!/bin/sh
set -eu
src=atlas/DialDirection.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.DialDirection." $2 }' "$src"
} | cloud-lean > .build/DialDirection.log || { head -45 .build/DialDirection.log; exit 1; }
python3 -B models/axioms.py "$src" .build/DialDirection.log
