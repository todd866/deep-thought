#!/bin/sh
set -eu
src=atlas/SharedFault.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.SharedFault." $2 }' "$src"
} | cloud-lean > .build/SharedFault.log || { head -45 .build/SharedFault.log; exit 1; }
python3 -B models/axioms.py "$src" .build/SharedFault.log
