#!/bin/sh
set -eu
src=atlas/ArrowTwin.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.ArrowTwin." $2 }' "$src"
} | cloud-lean > .build/ArrowTwin.log || { head -45 .build/ArrowTwin.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ArrowTwin.log
