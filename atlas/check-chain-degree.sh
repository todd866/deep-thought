#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p .build
src=atlas/ChainDegree.lean
{
  cat atlas/ParityChain.lean; sed "/^import /d" atlas/ChainMemory.lean atlas/ChainBoundary.lean atlas/ChainRelations.lean atlas/ChainOrder.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.ChainDegree." $2 }' "$src"
} | lean --stdin > .build/ChainDegree.log || { cat .build/ChainDegree.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ChainDegree.log
