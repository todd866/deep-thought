#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p .build
src=atlas/ChainOrder.lean
{
  cat atlas/ParityChain.lean; sed "/^import /d" atlas/ChainMemory.lean atlas/ChainBoundary.lean atlas/ChainRelations.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.ChainOrder." $2 }' "$src"
} | lean --stdin > .build/ChainOrder.log || { cat .build/ChainOrder.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ChainOrder.log
