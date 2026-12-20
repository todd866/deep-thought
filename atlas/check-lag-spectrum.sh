#!/bin/sh
set -eu
src=atlas/LagSpectrum.lean
mkdir -p .build
{
  cat atlas/LagContrast.lean; tail -n +2 atlas/LagDepth.lean; tail -n +2 atlas/LagBand.lean; tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.LagSpectrum." $2 }' "$src"
} | cloud-lean > .build/LagSpectrum.log || { cat .build/LagSpectrum.log; exit 1; }
python3 -B models/axioms.py "$src" .build/LagSpectrum.log
