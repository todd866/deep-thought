#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p .build
src=atlas/ChainGate.lean
{
  cat atlas/ParityChain.lean; sed "/^import /d" atlas/ChainMemory.lean atlas/ChainBoundary.lean atlas/ChainRelations.lean atlas/ChainOrder.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.ChainGate." $2 }' "$src"
} | lean --stdin > .build/ChainGate.log || { cat .build/ChainGate.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ChainGate.log
