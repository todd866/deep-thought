#!/bin/sh
set -eu
src=atlas/HiddenSpectrum.lean
mkdir -p .build
{
  cat atlas/RecordDivergence.lean
  sed "/^import /d" atlas/RecordTransfer.lean atlas/HiddenCurrent.lean atlas/ParityCurrent.lean atlas/ParityRigidity.lean atlas/HiddenTransfer.lean
  sed '/^import /d' "$src"
  awk '/^theorem / { print "#print axioms DeepThought.HiddenSpectrum." $2 }' "$src"
} | cloud-lean > .build/HiddenSpectrum.log || { tail -60 .build/HiddenSpectrum.log; exit 1; }
python3 -B models/axioms.py "$src" .build/HiddenSpectrum.log
