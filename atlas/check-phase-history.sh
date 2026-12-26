#!/bin/sh
set -eu
src=atlas/PhaseHistory.lean
mkdir -p .build
{
  cat atlas/NetworkClosure.lean; sed "/^import /d" "$src"
  awk '/^theorem / { print "#print axioms DeepThought.PhaseHistory." $2 }' "$src"
} | cloud-lean > .build/PhaseHistory.log || { cat .build/PhaseHistory.log; exit 1; }
python3 -B models/axioms.py "$src" .build/PhaseHistory.log
