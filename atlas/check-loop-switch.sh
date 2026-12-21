#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p .build
src=atlas/LoopSwitch.lean
{
  cat atlas/LoopPreference.lean; sed "/^import /d" "$src"
  awk '/^theorem / { print "#print axioms DeepThought.LoopSwitch." $2 }' "$src"
} | lean --stdin > .build/LoopSwitch.log || { cat .build/LoopSwitch.log; exit 1; }
python3 -B models/axioms.py "$src" .build/LoopSwitch.log
