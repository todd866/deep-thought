#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p .build
src=atlas/ChainMemory.lean
{
  cat atlas/ParityChain.lean; sed "/^import /d" "$src"
  awk '/^theorem / { print "#print axioms DeepThought.ChainMemory." $2 }' "$src"
} | lean --stdin > .build/ChainMemory.log || { cat .build/ChainMemory.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ChainMemory.log
