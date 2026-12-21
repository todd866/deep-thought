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
  sed '/^import /d' atlas/WavePerturbation.lean
  awk '/^theorem / { print "#print axioms DeepThought.WavePerturbation." $2 }' atlas/WavePerturbation.lean
} | cloud-lean > .build/WavePerturbation.log || { tail -60 .build/WavePerturbation.log; exit 1; }
python3 -B models/axioms.py atlas/WavePerturbation.lean .build/WavePerturbation.log
