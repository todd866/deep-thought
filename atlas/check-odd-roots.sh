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
  awk '/^theorem / { print "#print axioms DeepThought.OddRoots." $2 }' atlas/OddRoots.lean
} | cloud-lean > .build/OddRoots.log || { tail -60 .build/OddRoots.log; exit 1; }
python3 -B models/axioms.py atlas/OddRoots.lean .build/OddRoots.log
