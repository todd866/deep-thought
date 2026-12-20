#!/bin/sh
set -eu
src=atlas/ProbeScale.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.ProbeScale." $2 }' "$src"
} | cloud-lean > .build/ProbeScale.log || { cat .build/ProbeScale.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ProbeScale.log
