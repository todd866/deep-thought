#!/bin/sh
set -eu
src=atlas/MetricTwist.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.MetricTwist." $2 }' "$src"
} | cloud-lean > .build/MetricTwist.log || { cat .build/MetricTwist.log; exit 1; }
python3 -B models/axioms.py "$src" .build/MetricTwist.log
