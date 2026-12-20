#!/bin/sh
set -eu
src=atlas/PhaseMemory.lean
mkdir -p .build
{
  cat atlas/PhaseODE.lean
  sed "/^import /d" atlas/GainTrace.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.PhaseMemory." $2 }' "$src"
} | cloud-lean > .build/PhaseMemory.log || { cat .build/PhaseMemory.log; exit 1; }
python3 -B models/axioms.py "$src" .build/PhaseMemory.log
