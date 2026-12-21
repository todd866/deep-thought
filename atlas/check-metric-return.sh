#!/bin/sh
set -eu
src=atlas/MetricReturn.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.MetricReturn." $2 }' "$src"
} | cloud-lean > .build/MetricReturn.log || { cat .build/MetricReturn.log; exit 1; }
python3 -B models/axioms.py "$src" .build/MetricReturn.log
