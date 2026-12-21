#!/bin/sh
set -eu
src=atlas/BeatSelection.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.BeatSelection." $2 }' "$src"
} | cloud-lean > .build/BeatSelection.log || { cat .build/BeatSelection.log; exit 1; }
python3 -B models/axioms.py "$src" .build/BeatSelection.log
