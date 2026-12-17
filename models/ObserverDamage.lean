import ObserverOrder
import ObserverDither

namespace DeepThought.ObserverDamage
open ObserverCube

-- k is the positive count from the shifted grid at noise radius 10.
theorem protectedCount (b : Code) (n k : ℕ)
    (rounding : |(k:ℝ) - 29 * ((10 + trace b n)/20)| < 1) :
    9 ≤ k ∧ k + 9 ≤ 29 := by
  obtain ⟨u,v⟩ := abs_lt.mp rounding
  obtain ⟨lo,hi⟩ := abs_le.mp (ObserverDither.inside b n)
  have h : 8 < (k:ℝ) := by linarith
  have g : (k:ℝ) < 21 := by linarith
  have a : 8 < k := by exact_mod_cast h
  have c : k < 21 := by exact_mod_cast g
  omega

def bitCost (x y : Bool) : ℕ := if x = y then 0 else 1

def mismatch (x : Bool) (r : Option Bool) : ℕ :=
  match r with
  | none => 0
  | some y => bitCost x y

def missing (r : Option Bool) : ℕ := if r.isSome then 0 else 1

theorem localCost (x y : Bool) (r : Option Bool) :
    bitCost x y ≤ mismatch x r + mismatch y r + missing r := by
  cases x <;> cases y <;> cases r with
  | none => decide
  | some b => cases b <;> decide

theorem uniqueTag (x y : Fin 29 → Bool) (r : Fin 29 → Option Bool)
    (tags : (Fin 29 → Bool) → ℕ)
    (sep : tags x ≠ tags y → 8 ≤ ∑ i, bitCost (x i) (y i))
    (e s : ℕ) (budget : 2*e+s < 8)
    (hx : (∑ i, mismatch (x i) (r i)) ≤ e)
    (hy : (∑ i, mismatch (y i) (r i)) ≤ e)
    (hs : (∑ i, missing (r i)) ≤ s) : tags x = tags y := by
  by_contra ne
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => localCost (x i) (y i) (r i)
  simp only [Finset.sum_add_distrib] at h
  have := sep ne
  omega

end DeepThought.ObserverDamage
