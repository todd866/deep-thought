#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p .build
src=atlas/LoopSharing.lean
{
  cat atlas/LoopPreference.lean; sed "/^import /d" "$src"
  awk '/^theorem / { print "#print axioms DeepThought.LoopSharing." $2 }' "$src"
} | lean --stdin > .build/LoopSharing.log || { cat .build/LoopSharing.log; exit 1; }
python3 -B models/axioms.py "$src" .build/LoopSharing.log
