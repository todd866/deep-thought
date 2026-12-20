#!/bin/sh
set -eu
src=atlas/LagOrbit.lean
mkdir -p .build
{
  cat atlas/LagContrast.lean; tail -n +2 atlas/LagDepth.lean; tail -n +2 atlas/LagBand.lean; tail -n +2 atlas/LagSpectrum.lean; tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.LagOrbit." $2 }' "$src"
} | cloud-lean > .build/LagOrbit.log || { cat .build/LagOrbit.log; exit 1; }
python3 -B models/axioms.py "$src" .build/LagOrbit.log
