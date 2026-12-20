#!/bin/sh
set -eu
src=atlas/PhaseEnsemble.lean
mkdir -p .build
{
  cat atlas/PhaseObstruction.lean; tail -n +2 atlas/PhaseTransport.lean; tail -n +2 atlas/RelativeReturn.lean; tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.PhaseEnsemble." $2 }' "$src"
} | cloud-lean > .build/PhaseEnsemble.log || { cat .build/PhaseEnsemble.log; exit 1; }
python3 -B models/axioms.py "$src" .build/PhaseEnsemble.log
