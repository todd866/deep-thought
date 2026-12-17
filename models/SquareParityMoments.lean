import SquareParityKernel
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace DeepThought.SquareParityMoments
open DeepThought.SquareParityKernel

theorem binom_eq (k j : ℕ) : binom k j = k.choose j := by
  induction j with
  | zero => simp [binom]
  | succ j ih =>
    rw [binom, ih, ← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (Nat.succ_pos j)]

theorem moment_eq (law : Pairs) (j : ℕ) :
    moment law j = (law.map fun p => p.2 * p.1.choose j).sum := by
  suffices ∀ a : ℕ, law.foldl (fun z p => z + p.2 * binom p.1 j) a =
      a + (law.map fun p => p.2 * p.1.choose j).sum by
    simpa [moment] using this 0
  induction law with
  | nil => simp
  | cons p ps ih =>
    intro a
    rw [List.foldl_cons, ih, binom_eq]
    simp [Nat.add_assoc]

theorem normalized {r scale den odd j : ℕ} {law terms : Pairs} {upper : Bool}
    (ok : check r upper scale den odd law terms = true) (hj : j ≤ r) :
    (((law.map fun p => p.2 * p.1.choose j).sum : ℕ) : ℝ) / scale =
      ((64 : ℕ).choose j : ℝ) / 100^j := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, bne_iff_ne] at ok
  obtain ⟨⟨⟨⟨⟨⟨hs, _⟩, _⟩, _⟩, hm⟩, _⟩, _⟩ := ok
  have h := hm j (List.mem_range.mpr (Nat.lt_succ_of_le hj))
  rw [moment_eq, binom_eq, Nat.mul_comm scale] at h
  apply (div_eq_div_iff (by exact_mod_cast hs : (scale : ℝ) ≠ 0)
    (pow_ne_zero j (by norm_num : (100 : ℝ) ≠ 0))).mpr
  exact_mod_cast h

end DeepThought.SquareParityMoments
