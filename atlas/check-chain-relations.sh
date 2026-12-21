#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p .build
src=atlas/ChainRelations.lean
{
  cat atlas/ParityChain.lean; sed "/^import /d" atlas/ChainMemory.lean atlas/ChainBoundary.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.ChainRelations." $2 }' "$src"
} | lean --stdin > .build/ChainRelations.log || { cat .build/ChainRelations.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ChainRelations.log
