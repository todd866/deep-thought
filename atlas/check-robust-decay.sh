#!/bin/sh
set -eu
src=atlas/RobustDecay.lean
mkdir -p .build
{
  cat atlas/SilentDilation.lean; tail -n +2 atlas/ScalarReturn.lean; tail -n +3 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.RobustDecay." $2 }' "$src"
} | cloud-lean > .build/RobustDecay.log || { cat .build/RobustDecay.log; exit 1; }
python3 -B models/axioms.py "$src" .build/RobustDecay.log
