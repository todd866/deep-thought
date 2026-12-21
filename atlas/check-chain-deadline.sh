#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p .build
src=atlas/ChainDeadline.lean
{
  cat atlas/ParityChain.lean; sed "/^import /d" atlas/ChainMemory.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.ChainDeadline." $2 }' "$src"
} | lean --stdin > .build/ChainDeadline.log || { cat .build/ChainDeadline.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ChainDeadline.log
