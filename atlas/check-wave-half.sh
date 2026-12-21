#!/bin/bash
set -euo pipefail
repo=${1:-"$HOME/Projects/highdimensional"}
prefix=research_dossiers/ns_clock_2026-12-12/hilbert_spine/ops
mkdir -p .build
{
  echo 'import Mathlib'
  for name in Kernel Mirror World Odd; do
    git -C "$repo" show "df1ba57b8:$prefix/ClockHistory$name.lean" | sed '/^import /d; /^#print axioms /d'
    echo
  done
  sed '/^import /d' atlas/OddSpectrum.lean
  sed '/^import /d' atlas/OddRoots.lean
  sed '/^import /d' atlas/WavePerturbation.lean
  sed '/^import /d' atlas/WaveHalf.lean
  awk '/^theorem / { print "#print axioms DeepThought.WaveHalf." $2 }' atlas/WaveHalf.lean
} | cloud-lean > .build/WaveHalf.log || { tail -60 .build/WaveHalf.log; exit 1; }
python3 -B models/axioms.py atlas/WaveHalf.lean .build/WaveHalf.log
