#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p .build
src=atlas/LoopMemory.lean
{
  cat atlas/LoopPreference.lean; sed "/^import /d" atlas/LoopSwitch.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.LoopMemory." $2 }' "$src"
} | lean --stdin > .build/LoopMemory.log || { cat .build/LoopMemory.log; exit 1; }
python3 -B models/axioms.py "$src" .build/LoopMemory.log
