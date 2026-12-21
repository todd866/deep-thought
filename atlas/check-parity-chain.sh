#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p .build
src=atlas/ParityChain.lean
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.ParityChain." $2 }' "$src"
} | lean --stdin > .build/ParityChain.log || { cat .build/ParityChain.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ParityChain.log
