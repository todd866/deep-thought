#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p .build
src=atlas/ChainSpan.lean
{
  cat atlas/ParityChain.lean; sed "/^import /d" atlas/ChainMemory.lean atlas/ChainBoundary.lean atlas/ChainRelations.lean atlas/ChainOrder.lean atlas/ChainDegree.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.ChainSpan." $2 }' "$src"
} | lean --stdin > .build/ChainSpan.log || { cat .build/ChainSpan.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ChainSpan.log
