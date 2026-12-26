#!/bin/sh
set -eu
src=atlas/FaultStationary.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.FaultStationary." $2 }' "$src"
} | cloud-lean > .build/FaultStationary.log || { head -45 .build/FaultStationary.log; exit 1; }
python3 -B models/axioms.py "$src" .build/FaultStationary.log
