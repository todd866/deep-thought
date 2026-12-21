#!/bin/sh
set -eu
src=atlas/FoldOrder.lean
mkdir -p .build
{
  cat atlas/PortTour.lean
  sed '/^import /d' atlas/MirrorProgram.lean
  sed '/^import /d' atlas/AgeMirror.lean
  sed '/^import /d' atlas/PortPairs.lean
  sed '/^import /d' atlas/PairProgram.lean
  sed '/^import /d' atlas/SwitchWord.lean
  sed '/^import /d' atlas/AutoMirror.lean
  sed '/^import /d' atlas/MicroController.lean
  sed '/^import /d' atlas/HiddenMotion.lean
  sed '/^import /d' atlas/FiniteRigidity.lean
  sed '/^import /d' atlas/PrimeFolds.lean
  sed '/^import /d' atlas/FoldMemory.lean
  sed '/^import /d' "$src"
  awk '/^theorem / { print "#print axioms DeepThought.FoldOrder." $2 }' "$src"
} | cloud-lean > .build/FoldOrder.log || { cat .build/FoldOrder.log; exit 1; }
python3 -B models/axioms.py "$src" .build/FoldOrder.log
