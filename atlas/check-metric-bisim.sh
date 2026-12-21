#!/bin/sh
set -eu
src=atlas/MetricBisim.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.MetricBisim." $2 }' "$src"
} | cloud-lean > .build/MetricBisim.log || { cat .build/MetricBisim.log; exit 1; }
python3 -B models/axioms.py "$src" .build/MetricBisim.log
