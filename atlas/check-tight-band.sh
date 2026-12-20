#!/bin/sh
set -eu
src=atlas/TightBand.lean
base=.build/BU
mkdir -p "$base"
rev=d56282b3a994a2564cb509203e277fba822cfd89
fetch() {
  file="$base/$1.lean"
  if ! test -f "$file"; then
    curl -fsSL "https://raw.githubusercontent.com/mario-ullrich/Lean-ContMeasurements/$rev/BasicResults/$1.lean" -o "$file.tmp"
    echo "$2  $file.tmp" | shasum -a 256 -c -
    mv "$file.tmp" "$file"
  fi
  echo "$2  $file" | shasum -a 256 -c -
}
fetch GridSimplex 5494ef52fbed304550c591908208b6d7a37195afcbb91ac823c2f6e37cc9ea3d
fetch Tucker 35a2d4f32d3cbaa0e7edb51f7c3bf22fe688264515003235b41cc640995624f7
fetch BorsukUlam 2a2f6f598011342c03ebaede004ca5708a0779c532e5f885b4fafb237fb96825
{
  echo 'import Mathlib'
  for unit in GridSimplex Tucker BorsukUlam; do
    sed -e '/^module$/d' -e '/^public import /d' -e 's/^@\[expose\] public section$/section/' "$base/$unit.lean"
    echo
    echo end
  done
  sed '/^import Mathlib$/d' atlas/MovingBlindSpot.lean
  sed '/^import MovingBlindSpot$/d' atlas/ReturnClock.lean
  sed '/^import ReturnClock$/d' atlas/RelativeClock.lean
  sed '/^import RelativeClock$/d' atlas/ClockPrecision.lean
  sed '/^import ClockPrecision$/d' atlas/EnergyTail.lean
  sed '/^import Mathlib$/d' atlas/SparseEar.lean
  sed '/^import /d' atlas/RealRead.lean atlas/CollectiveRead.lean atlas/RealRings.lean atlas/FiniteBits.lean atlas/ClockOrbit.lean atlas/ClockBudget.lean atlas/ClockWords.lean atlas/ClockPaths.lean atlas/PhaseSlips.lean atlas/SlipSpeed.lean atlas/HiddenTravel.lean atlas/PhaseAction.lean atlas/StaggeredAction.lean atlas/TimingCircle.lean atlas/PhaseRank.lean atlas/PhaseFeedback.lean atlas/PhaseKernel.lean atlas/CosineBarrier.lean atlas/PhaseObstruction.lean atlas/TwoCosine.lean atlas/PolyPhase.lean atlas/FullPhase.lean atlas/PhaseForecast.lean atlas/SharedForecast.lean atlas/HorizonHints.lean "$src"
  awk '/^theorem / { print "#print axioms DeepThought.TightBand." $2 }' "$src"
} | cloud-lean > .build/TightBand.log || { cat .build/TightBand.log; exit 1; }
python3 -B models/axioms.py "$src" .build/TightBand.log
