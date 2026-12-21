#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p .build
src=atlas/InverseHorizon.lean
{
  echo "import Mathlib"; sed "/^import /d" atlas/ParityChain.lean; sed "/^import /d" atlas/ChainMemory.lean atlas/ChainBoundary.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.InverseHorizon." $2 }' "$src"
} | cloud-lean > .build/InverseHorizon.log || { cat .build/InverseHorizon.log; exit 1; }
python3 -B models/axioms.py "$src" .build/InverseHorizon.log
