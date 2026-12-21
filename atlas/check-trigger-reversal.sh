#!/bin/sh
set -eu
src=atlas/TriggerReversal.lean
mkdir -p .build
{
  cat atlas/PortTour.lean
  sed '/^import /d' atlas/MirrorProgram.lean
  sed '/^import /d' "$src"
  awk '/^theorem / { print "#print axioms DeepThought.TriggerReversal." $2 }' "$src"
} | cloud-lean > .build/TriggerReversal.log || { cat .build/TriggerReversal.log; exit 1; }
python3 -B models/axioms.py "$src" .build/TriggerReversal.log
