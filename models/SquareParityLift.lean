import SquareParityXor
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

noncomputable section
namespace DeepThought.SquareParityLift
open Finset

variable {α : Type} [Fintype α]
local notation "N" => Fintype.card α

def liftLaw (w : ℕ → ℝ) (e : Finset α) : ℝ :=
  w e.card / ((N).choose e.card : ℝ)

theorem nonneg (w : ℕ → ℝ) (hw : ∀ k ≤ N, 0 ≤ w k) (e : Finset α) :
    0 ≤ liftLaw w e :=
  div_nonneg (hw _ (card_le_univ e)) (Nat.cast_nonneg _)

theorem bySize (f : Finset α → ℝ) :
    ∑ e, f e = ∑ k ∈ range (N+1), ∑ e ∈ powersetCard k univ, f e := by
  have h : ∀ e ∈ (univ : Finset (Finset α)), e.card ∈ range (N+1) :=
    fun e _ => mem_range.mpr (Nat.lt_succ_of_le (card_le_univ e))
  rw [← sum_fiberwise_of_maps_to h]
  apply sum_congr rfl
  intro k _
  have he : univ.filter (fun e : Finset α => e.card = k) = powersetCard k univ := by
    ext e
    simp
  rw [he]

theorem preserve (w f : ℕ → ℝ) :
    ∑ e : Finset α, liftLaw w e * f e.card = ∑ k ∈ range (N+1), w k * f k := by
  rw [bySize]
  apply sum_congr rfl
  intro k hk
  have hp : ((N).choose k : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_of_lt_succ (mem_range.mp hk))).ne'
  calc
    _ = ∑ _e ∈ powersetCard k (univ : Finset α), w k / ((N).choose k : ℝ) * f k := by
      apply sum_congr rfl
      intro e he
      rw [liftLaw, (mem_powersetCard.mp he).2]
    _ = _ := by rw [sum_const, card_powersetCard, card_univ, nsmul_eq_mul]; field_simp

theorem mass (w : ℕ → ℝ) (hw : ∑ k ∈ range (N+1), w k = 1) :
    ∑ e : Finset α, liftLaw w e = 1 := by
  simpa [hw] using preserve (α := α) w (fun _ => 1)

theorem marginal [DecidableEq α] (w : ℕ → ℝ) (t : Finset α)
    (moment : ∑ k ∈ range (N+1), w k * (k.choose t.card : ℝ) =
      ((N).choose t.card : ℝ) / 100^t.card) :
    (∑ e : Finset α, if t ⊆ e then liftLaw w e else 0) = 1 / (100:ℝ)^t.card := by
  have ht : ((N).choose t.card : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (card_le_univ t)).ne'
  apply mul_left_cancel₀ ht
  rw [bySize, mul_sum, ← mul_div_assoc, mul_one, ← moment]
  apply sum_congr rfl
  intro k hk
  have hp : ((N).choose k : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_of_lt_succ (mem_range.mp hk))).ne'
  rw [← sum_filter]
  by_cases h : t.card ≤ k
  · have hsum : ∑ e ∈ (powersetCard k univ).filter (t ⊆ ·), liftLaw w e =
        ∑ _e ∈ (powersetCard k univ).filter (t ⊆ ·), w k / ((N).choose k : ℝ) := by
      apply sum_congr rfl
      intro e he
      rw [liftLaw, (mem_powersetCard.mp (mem_filter.mp he).1).2]
    rw [hsum, sum_const, card_filter_powersetCard_subset t univ k (subset_univ t) h,
      card_univ, nsmul_eq_mul, ← mul_assoc]
    have hc : ((N).choose t.card : ℝ) * ((N-t.card).choose (k-t.card) : ℝ) =
        ((N).choose k : ℝ) * (k.choose t.card : ℝ) := by
      exact_mod_cast (Nat.choose_mul (n := N) h).symm
    rw [hc]
    field_simp
  · have he : (powersetCard k univ).filter (t ⊆ ·) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro e he
      obtain ⟨hm, hs⟩ := mem_filter.mp he
      exact h ((mem_powersetCard.mp hm).2 ▸ card_le_card hs)
    simp [he, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge h)]

theorem mixed [DecidableEq α] (w : ℕ → ℝ) (r : ℕ)
    (mom : ∀ j ≤ r, ∑ k ∈ range (N+1), w k * (k.choose j : ℝ) =
      ((N).choose j : ℝ) / 100^j)
    (a b : Finset α) (dis : Disjoint a b) (hr : a.card + b.card ≤ r) :
    (∑ e : Finset α, if a ⊆ e ∧ Disjoint b e then liftLaw w e else 0) =
      1 / (100:ℝ)^a.card * (99/100)^b.card := by
  induction b using Finset.induction_on generalizing a with
  | empty =>
    simp only [card_empty, Nat.add_zero] at hr
    simpa using marginal w a (mom a.card hr)
  | @insert i b hi ih =>
    rw [card_insert_of_notMem hi] at hr ⊢
    have ha : i ∉ a := by
      intro h
      exact disjoint_left.mp dis h (mem_insert_self i b)
    have hab : Disjoint a b := dis.mono_right (subset_insert i b)
    have hib : Disjoint (insert i a) b := disjoint_insert_left.mpr ⟨hi, hab⟩
    have step (e : Finset α) :
        (if a ⊆ e ∧ Disjoint (insert i b) e then liftLaw w e else 0) =
        (if a ⊆ e ∧ Disjoint b e then liftLaw w e else 0) -
        (if insert i a ⊆ e ∧ Disjoint b e then liftLaw w e else 0) := by
      by_cases h : i ∈ e <;> simp [disjoint_insert_left, insert_subset_iff, h]
    simp_rw [step]
    rw [sum_sub_distrib, ih a hab (by omega),
        ih (insert i a) hib (by rw [card_insert_of_notMem ha]; omega),
        card_insert_of_notMem ha, pow_succ, pow_succ]
    ring

end DeepThought.SquareParityLift
end
