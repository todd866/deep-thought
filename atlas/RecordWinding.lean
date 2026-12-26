import Mathlib

namespace DeepThought.RecordWinding

-- Four unit steps cannot wind once around a six-cycle.
theorem square (x y : ℤ) (hx : -2 ≤ x ∧ x ≤ 2) (hy : -2 ≤ y ∧ y ≤ 2)
    (same : x % 6 = y % 6) : x = y := by omega

theorem classify (k : ℕ) (d : ℤ) (bound : -3*(k:ℤ) ≤ d ∧ d ≤ 3*(k:ℤ))
    (terminal : d % 6 = (3*(k:ℤ)) % 6) :
    ∃ j : Fin (k+1), d = 6*(j.val:ℤ) - 3*(k:ℤ) := by
  refine ⟨⟨((d + 3*(k:ℤ))/6).toNat, by omega⟩, ?_⟩
  simp only
  omega

def total (xs : List Bool) : ℤ :=
  (xs.map (fun b => if b then (3:ℤ) else -3)).sum

theorem realise (k : ℕ) (j : Fin (k+1)) :
    let xs := List.replicate j.val true ++ List.replicate (k-j.val) false
    xs.length = k ∧ total xs = 6*(j.val:ℤ) - 3*(k:ℤ) := by
  simp [total, List.sum_replicate]
  omega

-- A modular register counts signed crossings of the seam from vertex 5 to 0.
theorem edge (u v step : ℤ) (hu : 0 ≤ u ∧ u < 6) (hv : 0 ≤ v ∧ v < 6)
    (hs : step = 1 ∨ step = -1) (h : (u+step)%6 = v) :
    u+step = v + 6*(if u = 5 ∧ v = 0 then 1 else if u = 0 ∧ v = 5 then -1 else 0) := by
  split_ifs <;> omega

theorem distinct (k : ℕ) (i j : Fin (k+1)) (base : ℤ)
    (same : ((i.val:ℤ)+base) % (k+1:ℤ) = ((j.val:ℤ)+base) % (k+1:ℤ)) :
    i = j := by
  have h := Int.modEq_iff_dvd.mp (show Int.ModEq (k+1:ℤ) ((i.val:ℤ)+base)
    ((j.val:ℤ)+base) from same)
  rw [show ((j.val:ℤ)+base) - (i.val+base) = (j.val:ℤ)-i.val by ring] at h
  have t := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h (by omega)
  exact Fin.ext (by omega)
end DeepThought.RecordWinding

namespace DeepThought.RecordWinding
-- Cycle 000,100,110,111,011,001, with A in the low bit.
def colour (u : Fin 6) (a : Fin 3) : Bool :=
  if a.val = 0 then decide (1 ≤ u.val ∧ u.val ≤ 3)
  else if a.val = 1 then decide (2 ≤ u.val ∧ u.val ≤ 4)
  else decide (3 ≤ u.val ∧ u.val ≤ 5)

theorem halfTurn : ∀ u : Fin 6, ∀ d : Fin 6, d.val = 1 ∨ d.val = 5 →
    ∀ a : Fin 3, ∃! i : Fin 3,
      colour (u + (i.castLE (by decide : 3 ≤ 6))*d) a ≠ colour (u + (i.castLE (by decide : 3 ≤ 6))*d + d) a := by
  unfold ExistsUnique; decide

theorem projection : ∀ a : Fin 3, ∀ b : Fin 3, a ≠ b →
    ∀ x y : Bool, ∃ u : Fin 6, colour u a = x ∧ colour u b = y := by
  decide

end DeepThought.RecordWinding
