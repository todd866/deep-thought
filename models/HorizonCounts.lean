import RegistrationHorizon
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/-! A registration is a visit to one specified pattern of d relative bits.
We compare the uniform measure on all length-n words with the uniform measure
on constant words. Both have the same one-visit distribution. -/
namespace DeepThought.HorizonCounts
open Fintype

abbrev Pattern (d : ℕ) := Fin d → Bool
abbrev Word (d n : ℕ) := Fin n → Pattern d
abbrev Constant (d n : ℕ) := {w : Word d n // ∀ i j, w i = w j}

variable {d n : ℕ}

abbrev Miss (a : Pattern d) (n : ℕ) := {w : Word d n // ∀ i, w i ≠ a}
abbrev Hit (a : Pattern d) (n : ℕ) := {w : Word d n // ∃ i, w i = a}
abbrev ConstantHit (a : Pattern d) (n : ℕ) :=
  {w : Constant d n // ∃ i, w.val i = a}

theorem patterns (d : ℕ) : card (Pattern d) = 2^d := by
  rw [card_fun, card_bool, card_fin]

theorem words (d n : ℕ) : card (Word d n) = (2^d)^n := by
  rw [card_fun, patterns, card_fin]

theorem misses (a : Pattern d) (n : ℕ) : card (Miss a n) = (2^d - 1)^n := by
  let e : Miss a n ≃ (Fin n → {b : Pattern d // b ≠ a}) :=
    Equiv.subtypePiEquivPi (p := fun _ b => b ≠ a)
  rw [card_congr e, card_fun, card_fin, card_subtype_compl (fun b => b = a),
    patterns, card_subtype_eq]

theorem hits (a : Pattern d) (n : ℕ) : card (Hit a n) = (2^d)^n - (2^d - 1)^n := by
  let e : Hit a n ≃ {w : Word d n // ¬ ∀ i, w i ≠ a} :=
    Equiv.subtypeEquivRight fun _ => by simp
  rw [card_congr e, card_subtype_compl, words, misses]

/-- The cutoff concerns actual successful words. It includes ties. -/
theorem fresh_count (a : Pattern d) (n : ℕ) :
    card (Word d n) ≤ 2 * card (Hit a n) ↔ RegistrationHorizon.Fits n d := by
  rw [words, hits]
  unfold RegistrationHorizon.Fits RegistrationHorizon.Median
  have bound : (2^d - 1)^n ≤ (2^d)^n := Nat.pow_le_pow_left (Nat.sub_le _ _) _
  omega

/-- Fixing an outcome at one named visit leaves all other positions free. -/
theorem fiber (a : Pattern d) (i : Fin (n+1)) :
    card {w : Word d (n+1) // w i = a} = (2^d)^n := by
  let e : {w : Word d (n+1) // w i = a} ≃ Word d n :=
    { toFun := fun w => i.removeNth (α := fun _ => Pattern d) w.val
      invFun := fun v => ⟨i.insertNth (α := fun _ => Pattern d) a v, Fin.insertNth_apply_same ..⟩
      left_inv := by
        intro w
        apply Subtype.ext
        change i.insertNth (α := fun _ => Pattern d) a (i.removeNth w.val) = w.val
        rw [Fin.insertNth_removeNth]
        exact (congrArg (Function.update w.val i) w.property.symm).trans
          (Function.update_eq_self i w.val)
      right_inv := fun v => Fin.removeNth_insertNth (α := fun _ => Pattern d) i a v }
  exact (card_congr e).trans (words d n)

theorem constants (d : ℕ) (hn : 0 < n) : card (Constant d n) = 2^d := by
  let e : Constant d n ≃ Pattern d :=
    { toFun := fun w => w.val ⟨0, hn⟩
      invFun := fun a => ⟨fun _ => a, fun _ _ => rfl⟩
      left_inv := fun w => Subtype.ext (funext fun i => w.property ⟨0, hn⟩ i)
      right_inv := fun _ => rfl }
  exact (card_congr e).trans (patterns d)

theorem constant_fiber (a : Pattern d) (i : Fin n) :
    card {w : Constant d n // w.val i = a} = 1 := by
  refine card_eq_one_iff.mpr ⟨⟨⟨fun _ => a, fun _ _ => rfl⟩, rfl⟩, ?_⟩
  intro w
  exact Subtype.ext (Subtype.ext (funext fun j => (w.val.property j i).trans w.property))

/-- Equality of each one-position probability by cross multiplication. -/
theorem same_marginal (a : Pattern d) (i : Fin n) :
    card {w : Word d n // w i = a} * card (Constant d n) =
      card {w : Constant d n // w.val i = a} * card (Word d n) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n => rw [fiber, constants d (Nat.succ_pos _), constant_fiber, words, pow_succ, one_mul]

theorem constant_hits (a : Pattern d) (hn : 0 < n) : card (ConstantHit a n) = 1 := by
  refine card_eq_one_iff.mpr ⟨⟨⟨fun _ => a, fun _ _ => rfl⟩, ⟨⟨0, hn⟩, rfl⟩⟩, ?_⟩
  intro w
  obtain ⟨i, hi⟩ := w.property
  exact Subtype.ext (Subtype.ext (funext fun j => (w.val.property j i).trans hi))

theorem repeated_count (a : Pattern d) (hn : 0 < n) :
    card (Constant d n) ≤ 2 * card (ConstantHit a n) ↔ d ≤ 1 := by
  rw [constants d hn, constant_hits a hn, Nat.mul_one]
  exact Nat.pow_le_pow_iff_right (by decide : 1 < 2) (n := d) (m := 1)

private theorem half_iff (u v : ℕ) (hv : 0 < v) :
    (1 : ℝ)/2 ≤ (u : ℝ)/v ↔ v ≤ 2*u := by
  have pos : 0 < (v : ℝ) := by exact_mod_cast hv
  rw [div_le_div_iff₀ (by norm_num) pos, one_mul, mul_comm]
  exact_mod_cast Iff.rfl

theorem fresh_median (a : Pattern d) {k : ℕ} (hk : 0 < k) :
    (1 : ℝ)/2 ≤ (card (Hit a (2^k)) : ℝ) / card (Word d (2^k)) ↔ d ≤ k := by
  rw [half_iff _ _ (by rw [words]; exact Nat.pow_pos (Nat.pow_pos (by decide))),
    fresh_count, RegistrationHorizon.dyadic hk]

theorem repeated_median (a : Pattern d) (hn : 0 < n) :
    (1 : ℝ)/2 ≤ (card (ConstantHit a n) : ℝ) / card (Constant d n) ↔ d ≤ 1 := by
  rw [half_iff _ _ (by rw [constants d hn]; exact Nat.pow_pos (by decide)), repeated_count a hn]

/-- In the entire range 2 ≤ d ≤ k, identical single-visit marginals
coexist with opposite median decisions at the very same deadline. -/
theorem matched_disagreement (a : Pattern d) {k : ℕ} (hd : 1 < d) (hk : d ≤ k) :
    (∀ (b : Pattern d) (i : Fin (2^k)),
      card {w : Word d (2^k) // w i = b} * card (Constant d (2^k)) =
        card {w : Constant d (2^k) // w.val i = b} * card (Word d (2^k))) ∧
    (card (ConstantHit a (2^k)) : ℝ) / card (Constant d (2^k)) < (1 : ℝ)/2 ∧
    (1 : ℝ)/2 ≤ (card (Hit a (2^k)) : ℝ) / card (Word d (2^k)) := by
  refine ⟨fun b i => same_marginal b i, ?_, (fresh_median a (by omega)).mpr hk⟩
  exact lt_of_not_ge fun h =>
    (Nat.not_le_of_lt hd) ((repeated_median a (Nat.pow_pos (by decide))).mp h)

end DeepThought.HorizonCounts
