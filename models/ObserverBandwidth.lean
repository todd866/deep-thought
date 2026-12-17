import ObserverCover
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

noncomputable section
namespace DeepThought.ObserverBandwidth
open Real

def phaseCell (m : ℕ) (hm : 0 < m) (x : ℝ) : Fin m :=
  ⟨⌊m * Int.fract (x/π)⌋₊, (Nat.floor_lt (by positivity)).mpr
    (by exact mul_lt_of_lt_one_right (by positivity) (Int.fract_lt_one _))⟩

theorem residue (m : ℕ) (hm : 0 < m) (x y : ℝ) (e : phaseCell m hm x = phaseCell m hm y) : ∃ z : ℝ, |z| < π/m ∧ |sin (x-y)| = |sin z| := by
  have bound (a : ℝ) : ((phaseCell m hm a).val : ℝ) ≤ m * Int.fract (a/π) ∧
      m * Int.fract (a/π) < ((phaseCell m hm a).val : ℝ) + 1 :=
    ⟨Nat.floor_le (by positivity), Nat.lt_floor_add_one _⟩
  have u := bound x
  rw [e] at u
  have v := bound y
  let r := Int.fract (x/π) - Int.fract (y/π)
  have hr : |r| < 1/m := by
    unfold r
    rw [abs_lt, ← neg_div]
    constructor
    · apply (div_lt_iff₀ (by positivity)).mpr
      linarith
    · apply (lt_div_iff₀ (by positivity)).mpr
      linarith
  have id : x-y = r*π + ((⌊x/π⌋ - ⌊y/π⌋ : ℤ) : ℝ)*π := by
    unfold r
    rw [Int.fract, Int.fract, Int.cast_sub]
    field_simp
    ring
  rw [id, sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  refine ⟨r*π, ?_, rfl⟩
  rw [abs_mul, abs_of_pos pi_pos]
  exact (mul_lt_mul_of_pos_right hr pi_pos).trans_eq (by ring)

abbrev cell := phaseCell 16 (by decide)

theorem close (x y : ℝ) (e : cell x = cell y) : |sin (x-y)| < 1/4 := by
  obtain ⟨z,hz,h⟩ := residue 16 (by decide) x y e
  rw [h]
  norm_num at hz
  exact Real.abs_sin_le_abs.trans_lt (by linarith [pi_lt_four])

theorem collide (m : ℕ) (f : ℝ → Fin m) (r : ℝ)
    (small : ∀ x y, f x = f y → |sin (x-y)| < r) {k : ℕ} (t : Fin k → ℝ) (L : ℝ) (hL : 0 < L) :
    ∃ a : ℝ, L ≤ a ∧ a ≤ (m:ℝ)^k * L ∧ ∀ i, |sin (a*t i)| < r := by
  let b := fun j : Fin (m^k+1) => fun i => f (j.val * L * t i)
  obtain ⟨x,y,h,e⟩ := Fintype.exists_ne_map_eq_of_card_lt b (by simp)
  have order (p q : Fin (m^k+1)) (lt : q < p) (eq : b p = b q) :
      ∃ a : ℝ, L ≤ a ∧ a ≤ (m:ℝ)^k * L ∧ ∀ i, |sin (a*t i)| < r := by
    have lo : (q.val : ℝ)+1 ≤ p.val := by exact_mod_cast (show q.val+1 ≤ p.val by omega)
    have hi : (p.val : ℝ) ≤ (m:ℝ)^k := by exact_mod_cast (show p.val ≤ m^k by omega)
    refine ⟨((p.val : ℝ)-q.val)*L, ?_, ?_, ?_⟩
    · nlinarith
    · exact mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) q.val]) hL.le
    · intro i
      rw [sub_mul, sub_mul]
      exact small _ _ (congrFun eq i)
  rcases lt_or_gt_of_ne h with l|l
  · exact order y x l e.symm
  · exact order x y l e

theorem hidden {k : ℕ} (t : Fin k → ℝ) (L : ℝ) (hL : 0 < L) :
    ∃ a : ℝ, L ≤ a ∧ a ≤ 16^k * L ∧ ∀ i, |sin (a*t i)| < 1/4 := by
  exact collide 16 cell (1/4) close t L hL |>.imp fun a h => by norm_num at h; exact h

theorem midpoint {k : ℕ} (t : Fin k → ℝ) (L : ℝ) (hL : 0 < L) :
    ∃ a : ℝ, L ≤ a ∧ a ≤ 6^k * L ∧ ∃ y : ℝ → ℝ,
      ∀ i, |y (t i)| ≤ 1/4 ∧ |y (t i) - sin (a*t i)| ≤ 1/4 := by
  have small (x y : ℝ) (e : phaseCell 6 (by decide) x = phaseCell 6 (by decide) y) :
      |sin (x-y)| < 1/2 := by
    obtain ⟨z,hz,h⟩ := residue 6 (by decide) x y e
    norm_num at hz
    rw [h, abs_sin_eq_sin_abs_of_abs_le_pi (by linarith [pi_pos]), ← sin_pi_div_six]
    exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [abs_nonneg z,pi_pos])
      (by linarith [pi_pos]) hz
  obtain ⟨a,lo,hi,good⟩ := collide 6 _ _ small t L hL
  norm_num at hi
  refine ⟨a,lo,hi,fun u => sin (a*u)/2,fun i => ?_⟩
  have z := abs_lt.mp (good i)
  simp only [abs_le]
  constructor <;> constructor <;> linarith

theorem window (x : ℝ) (lo : π/5 ≤ x) (hi : x ≤ 4*π/5) : 1/2 < sin x := by
  rw [← sin_pi_div_six]
  by_cases e : x ≤ π/2
  · exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pi_pos]) e (by linarith [pi_pos])
  · rw [← sin_pi_sub x]
    exact sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pi_pos]) (by linarith)
      (by linarith [pi_pos])

theorem schedule (k : ℕ) (L a : ℝ) (hL : 0 < L) (lo : L ≤ a) (hi : a ≤ 4^k*L) :
    ∃ j : ℕ, (j < k ∨ (k = 0 ∧ j = 0)) ∧ 1/2 < sin (a*(π/(5*(4^j*L)))) := by
  induction k with
  | zero =>
    simp only [pow_zero, one_mul] at hi
    refine ⟨0, by omega, window _ ?_ ?_⟩ <;> simp only [pow_zero, one_mul] <;>
      rw [le_antisymm hi lo] <;> field_simp <;> linarith [pi_pos]
  | succ k ih =>
    by_cases e : a ≤ 4^k * L
    · obtain ⟨j,hj,u⟩ := ih e
      exact ⟨j,by omega,u⟩
    · refine ⟨k,by omega,window _ ?_ ?_⟩
      · field_simp
        nlinarith [mul_lt_mul_of_pos_right (lt_of_not_ge e) pi_pos]
      · rw [pow_succ] at hi
        field_simp
        nlinarith [mul_le_mul_of_nonneg_right hi pi_pos.le]

end DeepThought.ObserverBandwidth
