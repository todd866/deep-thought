#!/bin/sh
set -eu
src=atlas/EventPhase.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.EventPhase." $2 }' "$src"
} | cloud-lean > .build/EventPhase.log || { cat .build/EventPhase.log; exit 1; }
python3 -B models/axioms.py "$src" .build/EventPhase.log
