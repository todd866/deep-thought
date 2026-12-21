#!/bin/sh
set -eu
src=atlas/MetricLaw.lean
mkdir -p .build
{
  cat atlas/MetricHistory.lean; sed "/^import /d" atlas/MetricBalance.lean; sed "/^import /d" "$src"
  awk '/^theorem / { print "#print axioms DeepThought.MetricLaw." $2 }' "$src"
} | cloud-lean > .build/MetricLaw.log || { cat .build/MetricLaw.log; exit 1; }
python3 -B models/axioms.py "$src" .build/MetricLaw.log
