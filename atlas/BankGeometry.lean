import TaperedBank
import BankController
import Mathlib.Tactic.Positivity

namespace DeepThought.BankGeometry
open DeepThought.TaperedBank DeepThought.BankController

noncomputable section
def Box (r : ℝ) (z : Mode) : Prop := |z.1| ≤ r ∧ |z.2| ≤ r

/-- Grid coordinate for `t : Fin m`: in `[-m, m]`, and any two are more than `2` apart. -/
def pt (m : ℕ) (t : Fin m) : ℝ := (2 * (t.val : ℝ) + 1 - (m : ℝ)) + (t.val : ℝ) / (m : ℝ)

theorem pt_bound (m : ℕ) (t : Fin m) : |pt m t| ≤ (m : ℝ) := by
  rw [abs_le, pt]
  have hm : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt t.isLt)
  have ht : (t.val : ℝ) < (m : ℝ) := by exact_mod_cast t.isLt
  have h0 : (0 : ℝ) ≤ (t.val : ℝ) := Nat.cast_nonneg _
  have hq : (t.val : ℝ) / (m : ℝ) < 1 := (div_lt_iff₀ hm).2 (by rw [one_mul]; exact ht)
  have hd : (0 : ℝ) ≤ (t.val : ℝ) / (m : ℝ) := by positivity
  have hstep : (t.val : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast t.isLt
  constructor <;> linarith

theorem pt_sep (m : ℕ) {s t : Fin m} (h : s.val < t.val) : 2 < pt m t - pt m s := by
  rw [pt, pt]
  have hm : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt t.isLt)
  have h1 : (1 : ℝ) ≤ (t.val : ℝ) - (s.val : ℝ) := by
    have hs : (s.val : ℝ) + 1 ≤ (t.val : ℝ) := by exact_mod_cast h
    linarith
  have hd : (0 : ℝ) < (t.val : ℝ) / (m : ℝ) - (s.val : ℝ) / (m : ℝ) := by
    rw [← sub_div]; exact div_pos (by linarith) hm
  linarith

/-- Two modes driven by the same pulse list end in a common box only if their
coordinates differed by at most `2 * r`. -/
theorem backprop (r : ℝ) (z w : Mode) : ∀ l : List ℝ, Box r (runPulses l z) → Box r (runPulses l w) →
    |z.1 - w.1| ≤ 2 * r ∧ |z.2 - w.2| ≤ 2 * r := by
  intro l
  induction l generalizing z w with
  | nil =>
    intro h1 h2
    simp only [runPulses, Box] at h1 h2
    simp only [abs_le] at *
    constructor <;> constructor <;> linarith
  | cons a l ih =>
    simp only [runPulses]
    intro h1 h2
    have h := ih _ _ h1 h2
    simp only [tick] at h
    have e1 := abs_le.mp h.1
    have e2 := abs_le.mp h.2
    constructor <;> rw [abs_le] <;> constructor <;> linarith

/-- The bank built from the grid point `g`. -/
def gridPt (n : ℕ) (g : Grid n) : Fin n → Mode := fun i =>
  (pt (2^(i.val + 1)) (g i).1, pt (2^(i.val + 1)) (g i).2)

theorem gridPt_injective (n bits : ℕ) (select : (Fin n → Mode) → (Fin bits → Bool))
    (drive : (Fin bits → Bool) → Fin n → List ℝ)
    (ok : ∀ z : Fin n → Mode, (∀ i, Box (((2^(i.val + 1) : ℕ) : ℝ)) (z i)) →
      ∀ i, Box 1 (runPulses (drive (select z) i) (z i))) :
    Function.Injective
      (fun g : (i : Fin n) → Fin (2^(i.val + 1)) × Fin (2^(i.val + 1)) =>
        select (gridPt n g)) := by
  intro g g' hg
  have hg' : select (gridPt n g) = select (gridPt n g') := hg
  have hbx : ∀ (g : (i : Fin n) → Fin (2^(i.val + 1)) × Fin (2^(i.val + 1))) (j : Fin n),
      Box ((2^(j.val + 1) : ℕ) : ℝ) (gridPt n g j) := fun g j => by
    simp only [Box, gridPt]
    exact ⟨pt_bound _ _, pt_bound _ _⟩
  funext i
  have h1 := ok (gridPt n g) (hbx g) i
  have h2 := ok (gridPt n g') (hbx g') i
  rw [← hg'] at h2
  have hk := backprop 1 (gridPt n g i) (gridPt n g' i) (drive (select (gridPt n g)) i) h1 h2
  simp only [gridPt, mul_one] at hk
  have key : ∀ a b : Fin (2^(i.val + 1)),
      |pt (2^(i.val + 1)) a - pt (2^(i.val + 1)) b| ≤ 2 → a = b := by
    intro a b hab
    rcases lt_trichotomy a.val b.val with h | h | h
    · exact absurd (pt_sep _ h) (by linarith [abs_le.mp hab])
    · exact Fin.ext h
    · exact absurd (pt_sep _ h) (by linarith [abs_le.mp hab])
  exact Prod.ext (key _ _ hk.1) (key _ _ hk.2)

/-- Any shared selector that parks every active bank inside `Box 1` needs at least
`n*(n+1)` bits: one distinct output per grid point. -/
theorem dyadic_lower (n bits : ℕ) (select : (Fin n → Mode) → (Fin bits → Bool))
    (drive : (Fin bits → Bool) → Fin n → List ℝ)
    (ok : ∀ z : Fin n → Mode, (∀ i, Box (((2^(i.val + 1) : ℕ) : ℝ)) (z i)) →
      ∀ i, Box 1 (runPulses (drive (select z) i) (z i))) : n * (n + 1) ≤ bits :=
  budget n bits (fun g : Grid n => select (gridPt n g)) (gridPt_injective n bits select drive ok)

end
end DeepThought.BankGeometry
