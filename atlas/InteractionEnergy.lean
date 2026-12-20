import Mathlib

namespace DeepThought.InteractionEnergy
open Finset
open scoped RealInnerProductSpace
noncomputable section
variable {n : ℕ}
abbrev Word (n : ℕ) := Fin n → Bool
abbrev Mode (n : ℕ) := Finset (Fin n)

def flip (i : Fin n) (w : Word n) (j : Fin n) := if j = i then !(w j) else w j
def wave (S : Mode n) (w : Word n) : ℝ := ∏ j ∈ S, if w j then (-1:ℝ) else 1

theorem twice (i : Fin n) (w : Word n) : flip i (flip i w) = w := by
  funext j
  by_cases h : j = i <;> simp [flip,h]

theorem phase (S : Mode n) (i : Fin n) (w : Word n) :
    wave S (flip i w) = if i ∈ S then -wave S w else wave S w := by
  have same (T : Mode n) (ht : i ∉ T) : wave T (flip i w) = wave T w := by
    apply prod_congr rfl
    intro j hj
    simp [flip, show j ≠ i from fun e => ht (e ▸ hj)]
  split
  · rename_i h
    have a := same (S.erase i) (by simp)
    unfold wave at *
    rw [← mul_prod_erase _ _ h,
        ← mul_prod_erase S (fun j => if w j then (-1:ℝ) else 1) h, a]
    cases e : w i <;> simp [flip,e]
  · exact same S ‹_›

theorem orthogonal (S T : Mode n) :
    (∑ w : Word n, wave S w * wave T w) =
      if S = T then (Fintype.card (Word n) : ℝ) else 0 := by
  split
  · rename_i h
    subst T
    have one (w : Word n) : wave S w * wave S w = 1 := by
      unfold wave
      rw [← prod_mul_distrib]
      apply prod_eq_one
      intro j _
      split <;> norm_num
    simp [one]
  · rename_i ne
    obtain ⟨i,hi⟩ : ∃ i, ¬(i ∈ S ↔ i ∈ T) := by
      by_contra! h
      exact ne (Finset.ext h)
    let e : Equiv.Perm (Word n) := ⟨flip i,flip i,twice i,twice i⟩
    have h := Equiv.sum_comp e (fun w => wave S w * wave T w)
    have a (w : Word n) : wave S (e w) * wave T (e w) = -(wave S w * wave T w) := by
      change wave S (flip i w) * wave T (flip i w) = _
      rw [phase,phase]
      by_cases u : i ∈ S <;> by_cases v : i ∈ T <;> simp [u,v] at hi ⊢
    simp only [a, sum_neg_distrib] at h
    linarith

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def state (a : Mode n → H) (w : Word n) := ∑ S, wave S w • a S

theorem energy (a : Mode n → H) :
    (∑ w, ‖state a w‖^2) = (Fintype.card (Word n) : ℝ) * ∑ S, ‖a S‖^2 := by
  simp only [← real_inner_self_eq_norm_sq, state, sum_inner, inner_sum,
    real_inner_smul_left, real_inner_smul_right, ← mul_assoc]
  rw [sum_comm, Finset.mul_sum]
  apply sum_congr rfl
  intro S _
  rw [sum_comm]
  simp_rw [← Finset.sum_mul, orthogonal]
  simp

def part (a : Mode n → H) (i : Fin n) (S : Mode n) := if i ∈ S then a S else 0

theorem difference (a : Mode n → H) (i : Fin n) (w : Word n) :
    state a w - state a (flip i w) = (2:ℝ) • state (part a i) w := by
  unfold state
  rw [← sum_sub_distrib, Finset.smul_sum]
  apply sum_congr rfl
  intro S _
  rw [phase]
  by_cases h : i ∈ S <;> simp [h,part,two_smul]

def edgePower (a : Mode n → H) (i : Fin n) (w : Word n) :=
  ‖state a w - state a (flip i w)‖^2 / 4

theorem edgeSum (a : Mode n → H) (i : Fin n) :
    (∑ w, edgePower a i w) = (Fintype.card (Word n) : ℝ) * ∑ S, ‖part a i S‖^2 := by
  rw [← energy]
  apply sum_congr rfl
  intro w _
  unfold edgePower
  rw [difference, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ)<2)]
  ring

theorem spectrum (a : Mode n → H) :
    (∑ i, ∑ w, edgePower a i w) =
      (Fintype.card (Word n) : ℝ) * ∑ S, S.card * ‖a S‖^2 := by
  simp_rw [edgeSum]
  rw [← Finset.mul_sum, sum_comm]
  congr 1
  apply sum_congr rfl
  intro S _
  simp [part, apply_ite norm, ite_pow]

def complement (w : Word n) : Word n := fun i => !(w i)

theorem reverseWave (S : Mode n) (w : Word n) :
    wave S (complement w) = (-1:ℝ)^S.card * wave S w := by
  unfold wave
  rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  cases e : w i <;> simp [complement,e]

def oddPart (a : Mode n → H) (S : Mode n) := if Odd S.card then a S else 0

theorem oppositeSum (a : Mode n → H) :
    (∑ w, ‖state a w - state a (complement w)‖^2 / 4) =
      (Fintype.card (Word n) : ℝ) * ∑ S, ‖oddPart a S‖^2 := by
  rw [← energy]
  apply sum_congr rfl
  intro w _
  have h : state a w - state a (complement w) = (2:ℝ) • state (oddPart a) w := by
    unfold state
    rw [← sum_sub_distrib, Finset.smul_sum]
    apply sum_congr rfl
    intro S _
    rw [reverseWave]
    rcases Nat.even_or_odd S.card with e|e
    · simp [e.neg_one_pow,oddPart, Nat.not_odd_iff_even.mpr e]
    · simp [e.neg_one_pow,oddPart,e,two_smul]
  rw [h, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ)<2)]
  ring

theorem pairLimit (a : Mode n → H) (k : ℕ) (even : Even k)
    (degree : ∀ S, k < S.card → a S = 0) (q : ℝ)
    (edge : ∀ i w, q ≤ edgePower a i w)
    (opp : ∀ w, q ≤ ‖state a w - state a (complement w)‖^2 / 4) :
    ((n:ℝ)+1)*q ≤ k * ∑ S, ‖a S‖^2 := by
  have lo := Finset.sum_le_sum (s := univ) fun i _ =>
    Finset.sum_le_sum (s := univ) fun w _ => edge i w
  have hi := Finset.sum_le_sum (s := univ) fun w _ => opp w
  rw [spectrum] at lo
  rw [oppositeSum] at hi
  simp only [sum_const, card_univ, nsmul_eq_mul, Fintype.card_fin] at lo hi
  have p : 0 < (Fintype.card (Word n) : ℝ) := by positivity
  have b : (n:ℝ)*q ≤ ∑ S, S.card * ‖a S‖^2 := by
    apply le_of_mul_le_mul_left _ p
    rw [mul_left_comm]
    exact lo
  have c := le_of_mul_le_mul_left hi p
  rw [add_mul, one_mul, Finset.mul_sum]
  apply (add_le_add b c).trans
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro S _
  by_cases high : k < S.card
  · simp [degree S high,oddPart]
  have le := Nat.le_of_not_gt high
  unfold oddPart
  split
  · rename_i h
    have d : S.card + 1 ≤ k := lt_of_le_of_ne le (by intro e; rw [e] at h; exact (Nat.not_odd_iff_even.mpr even) h)
    have dc : (S.card:ℝ)+1 ≤ k := by exact_mod_cast d
    simpa [add_mul] using mul_le_mul_of_nonneg_right dc (sq_nonneg ‖a S‖)
  · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast le) (sq_nonneg _)

theorem localLimit (a : Mode n → H) (k : ℕ)
    (degree : ∀ S, k < S.card → a S = 0) (q : ℝ)
    (edge : ∀ i w, q ≤ edgePower a i w) :
    (n:ℝ)*q ≤ k * ∑ S, ‖a S‖^2 := by
  have lo := Finset.sum_le_sum (s := univ) fun i _ =>
    Finset.sum_le_sum (s := univ) fun w _ => edge i w
  rw [spectrum] at lo
  simp only [sum_const, card_univ, nsmul_eq_mul, Fintype.card_fin] at lo
  have p : 0 < (Fintype.card (Word n) : ℝ) := by positivity
  rw [mul_left_comm] at lo
  apply (le_of_mul_le_mul_left lo p).trans
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro S _
  by_cases high : k < S.card
  · simp [degree S high]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_of_not_gt high) (sq_nonneg _)

abbrev Axis (n : ℕ) := Option (Fin n)
def bit (w : Word n) : Axis n → Bool := fun i => i.elim false w
def pair (w : Word n) (i j : Axis n) : ℝ :=
  if i = j then 0 else if bit w i = bit w j then 1 else -1
def mismatch (w z : Word n) (i : Axis n) : ℝ := if bit w i = bit z i then 0 else 1

theorem pairEnergy (w : Word n) :
    (∑ i, ∑ j, (pair w i j)^2) = ((n:ℝ)+1)*n := by
  have e (i j : Axis n) : pair w i j ^ 2 = if i = j then (0:ℝ) else 1 := by
    unfold pair
    split <;> simp_all
  have row (i : Axis n) : (∑ j, pair w i j ^ 2) = (n:ℝ) := by
    simp_rw [e]
    have t (j : Axis n) : (if i = j then (0:ℝ) else 1) = 1 - (if i = j then 1 else 0) := by
      split <;> norm_num
    simp_rw [t]
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
    simp [Axis]
  simp [row, Axis]

theorem pairEntry (w z : Word n) (i j : Axis n) :
    (pair w i j - pair z i j)^2 / 4 =
      mismatch w z i + mismatch w z j - 2 * mismatch w z i * mismatch w z j := by
  by_cases h : i = j
  · subst j
    unfold mismatch
    split <;> norm_num [pair]
  · unfold pair mismatch
    cases bit w i <;> cases bit z i <;> cases bit w j <;> cases bit z j <;> norm_num [h]

theorem pairDistance (w z : Word n) :
    (∑ i, ∑ j, (pair w i j - pair z i j)^2 / 4) =
      2 * (∑ i, mismatch w z i) * ((n:ℝ)+1 - ∑ i, mismatch w z i) := by
  simp_rw [pairEntry, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_option, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_one, Axis, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

theorem pairFloor (w z : Word n) (ne : w ≠ z) :
    2*(n:ℝ) ≤ ∑ i, ∑ j, (pair w i j - pair z i j)^2 / 4 := by
  rw [pairDistance]
  obtain ⟨i,h⟩ := Function.ne_iff.mp ne
  have low : 1 ≤ ∑ j, mismatch w z j := by
    have e : mismatch w z (some i) = 1 := by simp [mismatch,bit,h]
    rw [← e]
    exact single_le_sum (f := mismatch w z) (fun j _ => by unfold mismatch; split <;> norm_num)
      (mem_univ _)
  have high : (∑ j, mismatch w z j) ≤ (n:ℝ) := by
    rw [Fintype.sum_option]
    have e : mismatch w z none = 0 := by simp [mismatch,bit]
    rw [e,zero_add]
    apply le_trans (b := ∑ _i : Fin n, (1:ℝ))
    · exact Finset.sum_le_sum fun j _ => by unfold mismatch; split <;> norm_num
    simp
  nlinarith [mul_nonneg (sub_nonneg.mpr low) (sub_nonneg.mpr high)]

theorem pairMode (i j : Axis n) (ne : i ≠ j) :
    ∃ S : Mode n, S.card ≤ 2 ∧ ∀ w : Word n, pair w i j = wave S w := by
  cases i with
  | none =>
    cases j with
    | none => contradiction
    | some b =>
      refine ⟨{b}, by simp, fun w => ?_⟩
      cases e : w b <;> simp [wave,pair,bit,e]
  | some a =>
    cases j with
    | none =>
      refine ⟨{a}, by simp, fun w => ?_⟩
      cases e : w a <;> simp [wave,pair,bit,e]
    | some b =>
      have h : a ≠ b := fun e => ne (congrArg some e)
      refine ⟨{a,b}, by simp [h], fun w => ?_⟩
      cases e : w a <;> cases f : w b <;> simp [wave,pair,bit,e,f,h]

end
end DeepThought.InteractionEnergy
