#!/bin/sh
set -eu
src=atlas/RelativeLaunch.lean
mkdir -p .build
{
  cat atlas/NetworkClosure.lean; sed "/^import /d" atlas/PhaseHistory.lean atlas/ContinuousHistory.lean atlas/AutonomousTrace.lean atlas/DyadicReplay.lean atlas/TolerantReplay.lean atlas/OnlineClock.lean atlas/SparseCorrections.lean atlas/SenderMemory.lean atlas/PhasePort.lean atlas/ClockOrigin.lean atlas/LaunchDelay.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.RelativeLaunch." $2 }' "$src"
} | cloud-lean > .build/RelativeLaunch.log || { cat .build/RelativeLaunch.log; exit 1; }
python3 -B models/axioms.py "$src" .build/RelativeLaunch.log
