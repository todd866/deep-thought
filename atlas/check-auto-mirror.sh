#!/bin/sh
set -eu
src=atlas/AutoMirror.lean
mkdir -p .build
{
  cat atlas/PortTour.lean
  sed '/^import /d' atlas/MirrorProgram.lean
  sed '/^import /d' atlas/AgeMirror.lean
  sed '/^import /d' atlas/PortPairs.lean
  sed '/^import /d' atlas/PairProgram.lean
  sed '/^import /d' atlas/SwitchWord.lean
  sed '/^import /d' "$src"
  awk '/^theorem / { print "#print axioms DeepThought.AutoMirror." $2 }' "$src"
} | cloud-lean > .build/AutoMirror.log || { cat .build/AutoMirror.log; exit 1; }
python3 -B models/axioms.py "$src" .build/AutoMirror.log
