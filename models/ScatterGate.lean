import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-! Two real vectors exchange deviations from their own means. The
coefficient matrix on deviations is an orthogonal reflection. No random
input, dissipation or choice of distinguished coordinate is required. -/
namespace DeepThought.ScatterGate
noncomputable section

abbrev Vec (ι : Type) := ι → ℝ
variable {ι : Type} [Fintype ι]

def avg (v : Vec ι) : ℝ := (∑ i, v i) / (Fintype.card ι : ℝ)

def err (v : Vec ι) (i : ι) : ℝ := v i - avg v

def sq (v : Vec ι) : ℝ := ∑ i, (v i) ^ 2

def visible (v u : Vec ι) : Vec ι := fun i =>
  avg v + (3/5) * err v i + (4/5) * err u i

def emitted (v u : Vec ι) : Vec ι := fun i =>
  avg u + (4/5) * err v i - (3/5) * err u i

def mix (z : Vec ι × Vec ι) : Vec ι × Vec ι := (visible z.1 z.2, emitted z.1 z.2)

theorem avg_add (v u : Vec ι) : avg (v + u) = avg v + avg u := by
  simp [avg, Finset.sum_add_distrib, add_div]

theorem avg_neg (v : Vec ι) : avg (-v) = -avg v := by
  simp [avg, neg_div]

theorem mix_add (z w : Vec ι × Vec ι) : mix (z + w) = mix z + mix w := by
  apply Prod.ext <;> funext i <;> simp [mix, visible, emitted, err, avg_add] <;> ring

theorem mix_neg (z : Vec ι × Vec ι) : mix (-z) = -mix z := by
  apply Prod.ext <;> funext i <;> simp [mix, visible, emitted, err, avg_neg] <;> ring

theorem mix_sub (z w : Vec ι × Vec ι) : mix (z - w) = mix z - mix w := by
  rw [sub_eq_add_neg, mix_add, mix_neg, sub_eq_add_neg]

theorem avg_permute (σ : Equiv.Perm ι) (v : Vec ι) : avg (v ∘ σ) = avg v := by
  unfold avg
  rw [show (∑ i, (v ∘ σ) i) = ∑ i, v i from Equiv.sum_comp σ v]

theorem permute (σ : Equiv.Perm ι) (v u : Vec ι) :
    mix (v ∘ σ, u ∘ σ) = (visible v u ∘ σ, emitted v u ∘ σ) := by
  apply Prod.ext <;> funext i <;> simp [mix, visible, emitted, err, avg_permute]

variable [Nonempty ι]

theorem card_avg (v : Vec ι) : (Fintype.card ι : ℝ) * avg v = ∑ i, v i := by
  have h : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact mul_div_cancel₀ _ h

theorem sum_err (v : Vec ι) : ∑ i, err v i = 0 := by
  simp [err, Finset.sum_sub_distrib, nsmul_eq_mul, card_avg]

theorem avg_visible (v u : Vec ι) : avg (visible v u) = avg v := by
  unfold avg
  simp [visible, Finset.sum_add_distrib, ← Finset.mul_sum, nsmul_eq_mul, card_avg, sum_err]

theorem avg_emitted (v u : Vec ι) : avg (emitted v u) = avg u := by
  unfold avg
  simp [emitted, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    nsmul_eq_mul, card_avg, sum_err]

theorem err_visible (v u : Vec ι) (i : ι) :
    err (visible v u) i = (3/5) * err v i + (4/5) * err u i := by
  rw [err, avg_visible]
  unfold visible
  ring

theorem err_emitted (v u : Vec ι) (i : ι) :
    err (emitted v u) i = (4/5) * err v i - (3/5) * err u i := by
  rw [err, avg_emitted]
  unfold emitted
  ring

theorem involution (z : Vec ι × Vec ι) : mix (mix z) = z := by
  obtain ⟨v, u⟩ := z
  apply Prod.ext <;> funext i
  · change visible (visible v u) (emitted v u) i = v i
    rw [visible, avg_visible, err_visible, err_emitted]
    unfold err
    ring
  · change emitted (visible v u) (emitted v u) i = u i
    rw [emitted, avg_emitted, err_visible, err_emitted]
    unfold err
    ring

/-- Squared amplitude splits into its constant and centred contributions. -/
theorem split_sq (v : Vec ι) :
    sq v = (Fintype.card ι : ℝ) * (avg v)^2 + sq (err v) := by
  calc
    sq v = ∑ i, ((avg v)^2 + 2 * avg v * err v i + (err v i)^2) := by
      apply Finset.sum_congr rfl
      intro i _
      unfold err
      ring
    _ = _ := by
      simp [sq, Finset.sum_add_distrib, ← Finset.mul_sum, sum_err, nsmul_eq_mul]

theorem err_energy (v u : Vec ι) :
    sq (err (visible v u)) + sq (err (emitted v u)) = sq (err v) + sq (err u) := by
  unfold sq
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [err_visible, err_emitted]
  ring

theorem energy (v u : Vec ι) : sq (visible v u) + sq (emitted v u) = sq v + sq u := by
  rw [split_sq (visible v u), split_sq (emitted v u), split_sq v, split_sq u,
    avg_visible, avg_emitted, add_add_add_comm, err_energy]
  ring

theorem distance (z w : Vec ι × Vec ι) :
    sq ((mix z).1 - (mix w).1) + sq ((mix z).2 - (mix w).2) =
      sq (z.1 - w.1) + sq (z.2 - w.2) := by
  have h := energy (z.1 - w.1) (z.2 - w.2)
  change sq (mix (z - w)).1 + sq (mix (z - w)).2 = _ at h
  rw [mix_sub] at h
  exact h

end
end DeepThought.ScatterGate
