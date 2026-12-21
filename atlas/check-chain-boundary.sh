#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p .build
src=atlas/ChainBoundary.lean
{
  cat atlas/ParityChain.lean; sed "/^import /d" atlas/ChainMemory.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.ChainBoundary." $2 }' "$src"
} | lean --stdin > .build/ChainBoundary.log || { cat .build/ChainBoundary.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ChainBoundary.log
