#!/bin/sh
set -eu
src=atlas/UnclockedMemory.lean
mkdir -p .build
{
  cat atlas/PhaseODE.lean
  sed "/^import /d" atlas/GainTrace.lean atlas/PhaseMemory.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.UnclockedMemory." $2 }' "$src"
} | cloud-lean > .build/UnclockedMemory.log || { cat .build/UnclockedMemory.log; exit 1; }
python3 -B models/axioms.py "$src" .build/UnclockedMemory.log
