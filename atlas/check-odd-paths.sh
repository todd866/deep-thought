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
  sed '/^import /d' atlas/OddSuspension.lean
  sed '/^import /d' atlas/OddDyadic.lean
  sed '/^import /d' atlas/OddPaths.lean
  awk '/^theorem / { print "#print axioms DeepThought.OddPaths." $2 }' atlas/OddPaths.lean
} | cloud-lean > .build/OddPaths.log || { tail -60 .build/OddPaths.log; exit 1; }
python3 -B models/axioms.py atlas/OddPaths.lean .build/OddPaths.log
