#!/bin/sh
set -eu
src=atlas/SwitchWord.lean
mkdir -p .build
{
  cat atlas/PortTour.lean
  sed '/^import /d' atlas/MirrorProgram.lean
  sed '/^import /d' atlas/AgeMirror.lean
  sed '/^import /d' atlas/PortPairs.lean
  sed '/^import /d' atlas/PairProgram.lean
  sed '/^import /d' "$src"
  awk '/^theorem / { print "#print axioms DeepThought.SwitchWord." $2 }' "$src"
} | cloud-lean > .build/SwitchWord.log || { cat .build/SwitchWord.log; exit 1; }
python3 -B models/axioms.py "$src" .build/SwitchWord.log
