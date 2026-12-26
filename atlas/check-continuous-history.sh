#!/bin/sh
set -eu
src=atlas/ContinuousHistory.lean
mkdir -p .build
{
  cat atlas/NetworkClosure.lean; sed "/^import /d" atlas/PhaseHistory.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.ContinuousHistory." $2 }' "$src"
} | cloud-lean > .build/ContinuousHistory.log || { cat .build/ContinuousHistory.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ContinuousHistory.log
