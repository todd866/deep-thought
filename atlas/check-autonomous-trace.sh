#!/bin/sh
set -eu
src=atlas/AutonomousTrace.lean
mkdir -p .build
{
  cat atlas/NetworkClosure.lean; sed "/^import /d" atlas/PhaseHistory.lean atlas/ContinuousHistory.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.AutonomousTrace." $2 }' "$src"
} | cloud-lean > .build/AutonomousTrace.log || { cat .build/AutonomousTrace.log; exit 1; }
python3 -B models/axioms.py "$src" .build/AutonomousTrace.log
