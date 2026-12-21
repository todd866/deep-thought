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
  sed '/^import /d' atlas/EdgeWave.lean
  sed '/^import /d' atlas/HiddenHalf.lean
  awk '/^theorem / { print "#print axioms DeepThought.HiddenHalf." $2 }' atlas/HiddenHalf.lean
} | cloud-lean > .build/HiddenHalf.log || { tail -60 .build/HiddenHalf.log; exit 1; }
python3 -B models/axioms.py atlas/HiddenHalf.lean .build/HiddenHalf.log
