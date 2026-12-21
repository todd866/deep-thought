#!/bin/sh
set -eu
src=atlas/FlowShear.lean
mkdir -p .build
{
  cat atlas/FlowContrast.lean; sed "/^import /d" "$src"
  awk '/^theorem / { print "#print axioms DeepThought.FlowShear." $2 }' "$src"
} | cloud-lean > .build/FlowShear.log || { cat .build/FlowShear.log; exit 1; }
python3 -B models/axioms.py "$src" .build/FlowShear.log
