#!/bin/sh
set -eu
src=atlas/FaultEdge.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.FaultEdge." $2 }' "$src"
} | cloud-lean > .build/FaultEdge.log || { head -45 .build/FaultEdge.log; exit 1; }
python3 -B models/axioms.py "$src" .build/FaultEdge.log
