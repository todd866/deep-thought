#!/bin/sh
set -eu
src=atlas/LabelMemory.lean
mkdir -p .build
{
  cat "$src"
  awk '/^theorem / { print "#print axioms DeepThought.LabelMemory." $2 }' "$src"
} | cloud-lean > .build/LabelMemory.log || { head -45 .build/LabelMemory.log; exit 1; }
python3 -B models/axioms.py "$src" .build/LabelMemory.log
