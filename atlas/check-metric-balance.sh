#!/bin/sh
set -eu
src=atlas/MetricBalance.lean
mkdir -p .build
{
  cat atlas/MetricHistory.lean; sed "/^import /d" "$src"
  awk '/^theorem / { print "#print axioms DeepThought.MetricBalance." $2 }' "$src"
} | cloud-lean > .build/MetricBalance.log || { cat .build/MetricBalance.log; exit 1; }
python3 -B models/axioms.py "$src" .build/MetricBalance.log
