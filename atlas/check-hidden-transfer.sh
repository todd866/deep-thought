#!/bin/sh
set -eu
src=atlas/HiddenTransfer.lean
mkdir -p .build
{
  cat atlas/RecordDivergence.lean
  sed "/^import /d" atlas/RecordTransfer.lean atlas/HiddenCurrent.lean atlas/ParityCurrent.lean atlas/ParityRigidity.lean
  sed '/^import /d' "$src"
  awk '/^theorem / { print "#print axioms DeepThought.HiddenTransfer." $2 }' "$src"
} | cloud-lean > .build/HiddenTransfer.log || { tail -60 .build/HiddenTransfer.log; exit 1; }
python3 -B models/axioms.py "$src" .build/HiddenTransfer.log
