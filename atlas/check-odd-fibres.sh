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
  sed '/^import /d' atlas/OddFibres.lean
  awk '/^theorem / { print "#print axioms DeepThought.OddFibres." $2 }' atlas/OddFibres.lean
} | cloud-lean > .build/OddFibres.log || { tail -60 .build/OddFibres.log; exit 1; }
python3 -B models/axioms.py atlas/OddFibres.lean .build/OddFibres.log
