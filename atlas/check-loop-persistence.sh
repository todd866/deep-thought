#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p .build
src=atlas/LoopPersistence.lean
{
  cat atlas/LoopPreference.lean; sed "/^import /d" atlas/LoopSwitch.lean atlas/LoopMemory.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.LoopPersistence." $2 }' "$src"
} | lean --stdin > .build/LoopPersistence.log || { cat .build/LoopPersistence.log; exit 1; }
python3 -B models/axioms.py "$src" .build/LoopPersistence.log
