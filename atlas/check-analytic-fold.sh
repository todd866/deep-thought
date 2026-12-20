#!/bin/sh
set -eu
src=atlas/AnalyticFold.lean
mkdir -p .build
{
  cat atlas/SmoothFold.lean; tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.AnalyticFold." $2 }' "$src"
} | cloud-lean > .build/AnalyticFold.log || { cat .build/AnalyticFold.log; exit 1; }
python3 -B models/axioms.py "$src" .build/AnalyticFold.log
