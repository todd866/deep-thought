#!/bin/sh
set -eu
src=atlas/FlowContrast.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.FlowContrast." $2 }' "$src"
} | cloud-lean > .build/FlowContrast.log || { cat .build/FlowContrast.log; exit 1; }
python3 -B models/axioms.py "$src" .build/FlowContrast.log
