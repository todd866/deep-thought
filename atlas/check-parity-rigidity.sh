#!/bin/sh
set -eu
src=atlas/ParityRigidity.lean
mkdir -p .build
{
  cat atlas/HiddenCurrent.lean; sed "/^import /d" atlas/ParityCurrent.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.ParityRigidity." $2 }' "$src"
} | cloud-lean > .build/ParityRigidity.log || { cat .build/ParityRigidity.log; exit 1; }
python3 -B models/axioms.py "$src" .build/ParityRigidity.log
