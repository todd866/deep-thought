#!/bin/sh
set -eu
src=atlas/HarmonicBackup.lean
mkdir -p .build
{
  cat atlas/HarmonicGrid.lean; tail -n +2 atlas/PhaseLockGrid.lean; tail -n +2 atlas/HarmonicOrder.lean; tail -n +2 "$src"
  awk '/^theorem / { print "#print axioms DeepThought.HarmonicBackup." $2 }' "$src"
} | cloud-lean > .build/HarmonicBackup.log || { cat .build/HarmonicBackup.log; exit 1; }
python3 -B models/axioms.py "$src" .build/HarmonicBackup.log
