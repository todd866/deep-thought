#!/bin/sh
set -eu
src=atlas/CyclicBroadcast.lean
mkdir -p .build
{
  cat atlas/SlipSchedule.lean
  sed '/^import Mathlib$/d' "$src"
  awk '/^theorem / { print "#print axioms DeepThought.CyclicBroadcast." $2 }' "$src"
  cat <<'LEAN'
open DeepThought.CyclicBroadcast DeepThought.SlipSchedule
example (n : ℕ) :
    localRead (radius n) (@encode n) (@decode n) ∧
    ∀ m : ℕ, ∀ δ : ℝ, 0 < δ →
      ∀ E : (Fin n → ℝ) → Fin m, ∀ D : Fin n → ℝ → Fin m → Bool,
      localRead δ E D → count n ≤ m := by
  refine ⟨broadcast n,?_⟩
  intro m δ h E D R
  have b := broadcastLower h n E D R
  rw [Fintype.card_fin] at b
  unfold count
  omega

-- The upper bound applies to every alternative code of the same size.
example (n : ℕ) (δ : ℝ)
    (E : (Fin (n+1) → ℝ) → Fin (count (n+1)))
    (D : Fin (n+1) → ℝ → Fin (count (n+1)) → Bool)
    (H : localRead δ E D) : δ ≤ radius (n+1) := by
  have sz : Fintype.card (Fin (count (n+1))) + 1 = 2^(n+1+1) := by
    rw [Fintype.card_fin]
    unfold count
    exact Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))
  simpa [radius] using minimumRadius n sz E D H
LEAN
} | cloud-lean > .build/CyclicBroadcast.log || { cat .build/CyclicBroadcast.log; exit 1; }
python3 -B models/axioms.py "$src" .build/CyclicBroadcast.log
