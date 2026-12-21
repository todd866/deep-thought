#!/bin/bash
set -euo pipefail
repo=${1:-"$HOME/Projects/highdimensional"}
prefix=research_dossiers/ns_clock_2026-12-12/hilbert_spine/ops
mkdir -p .build
{
  echo 'import Mathlib'
  for name in Kernel Mirror World Odd; do
    git -C "$repo" show "df1ba57b8:$prefix/ClockHistory$name.lean" | sed '/^import /d'
    echo
  done
  sed '/^import /d' atlas/OddTrace.lean
  cat <<'LEAN'
namespace DeepThought.OddTrace
open ClockEcho ClockEcho.HistoryKernel ClockEcho.HistoryMirror ClockEcho.HistoryWorld
theorem waveHidden (k t b r : ℕ) :
    ∃ u : ℕ, u ≡ r [MOD 2^b] ∧ ∀ j : ℕ,
      box 0 (HistoryOdd.sq k) (run world (u+j)) = box 0 (HistoryOdd.sq k) (run world (t+j)) := by
  have eq : period k = HistoryOdd.period k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [period, HistoryOdd.period, ih]
  apply hidden (k := k) (obs := fun i => box 0 (HistoryOdd.sq k) (run world i)) _ t b r
  intro p hp
  exact ((HistoryOdd.oscillation k).2 p).mpr (eq ▸ hp)
#print axioms waveHidden
end DeepThought.OddTrace
LEAN
} | cloud-lean > .build/OddWave.log || { head -50 .build/OddWave.log; exit 1; }
grep -Fx "'DeepThought.OddTrace.waveHidden' depends on axioms: [propext, Classical.choice, Quot.sound]" .build/OddWave.log
