#!/bin/sh
set -eu
src=atlas/PrimeFolds.lean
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
  sed '/^import /d' "$src"
  awk '/^theorem / { print "#print axioms DeepThought.PrimeFolds." $2 }' "$src"
} | cloud-lean > .build/PrimeFolds.log || { cat .build/PrimeFolds.log; exit 1; }
python3 -B models/axioms.py "$src" .build/PrimeFolds.log
