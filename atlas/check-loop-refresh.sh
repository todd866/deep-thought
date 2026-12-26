#!/bin/sh
set -eu
src=atlas/LoopRefresh.lean
mkdir -p .build
{
  echo "import Mathlib"; sed "/^import /d" atlas/LoopPreference.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.LoopRefresh." $2 }' "$src"
} | cloud-lean > .build/LoopRefresh.log || { cat .build/LoopRefresh.log; exit 1; }
python3 -B models/axioms.py "$src" .build/LoopRefresh.log
