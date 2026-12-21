#!/bin/bash
set -euo pipefail
repo=${1:-"$HOME/Projects/highdimensional"}
prefix=research_dossiers/ns_clock_2026-12-12/hilbert_spine/ops
mkdir -p .build
{
  cat atlas/PeriodLimit.lean
  sed '/^import /d' atlas/FiniteObserver.lean atlas/MemoryClock.lean atlas/BlockMemory.lean atlas/PhaseSupply.lean
  for name in Kernel Mirror World Odd; do
    git -C "$repo" show "df1ba57b8:$prefix/ClockHistory$name.lean" | sed '/^import /d; /^#print axioms /d'
    echo
  done
  sed '/^import /d' atlas/OddSpectrum.lean
  sed '/^import /d' atlas/OddRoots.lean
  sed '/^import /d' atlas/LocalReturn.lean
  sed '/^import /d' atlas/OddMemory.lean
  awk '/^theorem / { print "#print axioms DeepThought.OddMemory." $2 }' atlas/OddMemory.lean
} | cloud-lean > .build/OddMemory.log || { tail -60 .build/OddMemory.log; exit 1; }
python3 -B models/axioms.py atlas/OddMemory.lean .build/OddMemory.log
