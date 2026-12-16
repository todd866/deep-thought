import ScatterGate
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp

/-! With the mean fixed at zero, prescribing one component forces the
others to cancel it. Equal sharing of that cancellation minimises the
sum of squares. The criterion without division also covers one component. -/
namespace DeepThought.ScatterRadius
open ScatterGate Finset
open scoped Classical
noncomputable section

variable {ι : Type} [Fintype ι] [Nonempty ι]

private theorem size : 1 ≤ (Fintype.card ι : ℝ) := by
  exact_mod_cast (show 1 ≤ Fintype.card ι from Fintype.card_pos)

private theorem others (i : ι) :
    ((univ.erase i).card : ℝ) = (Fintype.card ι : ℝ) - 1 := by
  rw [card_erase_of_mem (mem_univ i), card_univ, Nat.cast_sub Fintype.card_pos, Nat.cast_one]

private theorem cancel (i : ι) {u : Vec ι} (hu : avg u = 0) :
    ∑ j ∈ univ.erase i, u j = -u i := by
  have e := sum_erase_add univ u (mem_univ i)
  rw [← card_avg, hu, mul_zero] at e
  exact eq_neg_of_add_eq_zero_left e

/-- The excess over the optimum is the sum of squared deviations
from the equal compensating value on the remaining coordinates. -/
theorem decomposition (i : ι) {u : Vec ι} (hu : avg u = 0)
    (hd : 1 < (Fintype.card ι : ℝ)) :
    ScatterGate.sq u = (Fintype.card ι : ℝ) * (u i)^2 / ((Fintype.card ι : ℝ) - 1) +
      ∑ j ∈ univ.erase i, (u j + u i / ((Fintype.card ι : ℝ) - 1))^2 := by
  have rest : ∑ j ∈ univ.erase i, (u j)^2 = ScatterGate.sq u - (u i)^2 :=
    eq_sub_of_add_eq (sum_erase_add univ (fun j => (u j)^2) (mem_univ i))
  have expand (x y : ℝ) : (x + y)^2 = x^2 + 2*y*x + y^2 := by ring
  simp only [expand, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul,
    rest, cancel i hu, others]
  have hn := (sub_pos.mpr hd).ne'
  field_simp
  ring

theorem bound (i : ι) {u : Vec ι} (hu : avg u = 0) :
    (Fintype.card ι : ℝ) * (u i)^2 ≤ ((Fintype.card ι : ℝ) - 1) * ScatterGate.sq u := by
  rcases eq_or_lt_of_le (size (ι := ι)) with h | h
  · have he : univ.erase i = ∅ := by
      apply card_eq_zero.mp
      exact_mod_cast (show ((univ.erase i).card : ℝ) = 0 by rw [others, ← h, sub_self])
    have hi := cancel i hu
    simp [he] at hi
    simp [hi, ← h]
  · rw [mul_comm ((Fintype.card ι : ℝ) - 1), ← div_le_iff₀ (sub_pos.mpr h), decomposition i hu h]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)

def witness (i : ι) (x : ℝ) : Vec ι :=
  fun j => if j = i then x else -(x / ((Fintype.card ι : ℝ) - 1))

theorem optimal (i : ι) (x : ℝ) (hd : 1 < (Fintype.card ι : ℝ)) :
    avg (witness i x) = 0 ∧
    ScatterGate.sq (witness i x) = (Fintype.card ι : ℝ) * x^2 / ((Fintype.card ι : ℝ) - 1) ∧
    witness i x i = x := by
  have self : witness i x i = x := by simp [witness]
  have off (j : ι) (hj : j ∈ univ.erase i) :
      witness i x j = -(x / ((Fintype.card ι : ℝ) - 1)) := by
    simp [witness, (mem_erase.mp hj).1]
  have mean : avg (witness i x) = 0 := by
    have e : (∑ j ∈ univ.erase i, witness i x j) =
        ∑ _j ∈ univ.erase i, -(x / ((Fintype.card ι : ℝ) - 1)) := sum_congr rfl off
    rw [avg, ← sum_erase_add univ _ (mem_univ i), e, sum_const, nsmul_eq_mul,
      others, self, mul_neg, mul_div_cancel₀ _ (sub_pos.mpr hd).ne', neg_add_cancel, zero_div]
  refine ⟨mean, ?_, self⟩
  rw [decomposition i mean hd, self, add_eq_left]
  exact sum_eq_zero fun j hj => by simp [off j hj]

/-- Sharp feasibility for every nonempty finite coordinate set. In the
singleton case the right hand side forces the sole component to vanish. -/
theorem feasible (i : ι) (x : ℝ) {B : ℝ} (hB : 0 ≤ B) :
    (∃ u : Vec ι, avg u = 0 ∧ ScatterGate.sq u ≤ B ∧ u i = x) ↔
      (Fintype.card ι : ℝ) * x^2 ≤ ((Fintype.card ι : ℝ) - 1) * B := by
  constructor
  · rintro ⟨u, hu, hb, rfl⟩
    exact (bound i hu).trans (mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr size))
  · intro h
    rcases eq_or_lt_of_le (size (ι := ι)) with he | hd
    · rw [← he, one_mul, sub_self, zero_mul] at h
      have hx := sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg x))
      exact ⟨0, by simp [avg], by simpa [ScatterGate.sq] using hB, by simp [hx]⟩
    · obtain ⟨hm, he, hi⟩ := optimal i x hd
      refine ⟨witness i x, hm, ?_, hi⟩
      rw [he, div_le_iff₀ (sub_pos.mpr hd), mul_comm B]
      exact h

end
end DeepThought.ScatterRadius
