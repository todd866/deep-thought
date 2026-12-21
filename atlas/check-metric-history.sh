#!/bin/sh
set -eu
src=atlas/MetricHistory.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.MetricHistory." $2 }' "$src"
} | cloud-lean > .build/MetricHistory.log || { cat .build/MetricHistory.log; exit 1; }
python3 -B models/axioms.py "$src" .build/MetricHistory.log
