#!/bin/sh
set -eu
src=atlas/ClockDetection.lean
mkdir -p .build
{
  cat atlas/NetworkClosure.lean; sed "/^import /d" atlas/PhaseHistory.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.ClockDetection." $2 }' "$src"
} | cloud-lean > .build/ClockDetection.log || { cat .build/ClockDetection.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ClockDetection.log
