#!/bin/sh
set -eu
src=atlas/MetricOptimal.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.MetricOptimal." $2 }' "$src"
} | cloud-lean > .build/MetricOptimal.log || { cat .build/MetricOptimal.log; exit 1; }
python3 -B models/axioms.py "$src" .build/MetricOptimal.log
