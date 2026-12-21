#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p .build
src=atlas/LoopPreference.lean
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.LoopPreference." $2 }' "$src"
} | lean --stdin > .build/LoopPreference.log || { cat .build/LoopPreference.log; exit 1; }
python3 -B models/axioms.py "$src" .build/LoopPreference.log
