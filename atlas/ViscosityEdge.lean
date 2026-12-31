import Mathlib

namespace DeepThought.ViscosityEdge

/-- The bad parameters above a witness form a closed bounded set.
Openness of regularity and the large-viscosity estimate are analytic inputs. -/
theorem last_failure (bad : Set ℝ) (a b : ℝ) (ha : a ∈ bad) (ha' : 0 < a)
    (closed : IsClosed (bad ∩ Set.Ici a)) (upper : ∀ v ∈ bad, v ≤ b) :
    ∃ v, 0 < v ∧ IsGreatest bad v := by
  let s := bad ∩ Set.Ici a
  have ne : s.Nonempty := ⟨a, ha, Set.mem_Ici.mpr le_rfl⟩
  have bd : BddAbove s := ⟨b, fun v hv => upper v hv.1⟩
  have mem : sSup s ∈ s := closed.csSup_mem ne bd
  refine ⟨sSup s, lt_of_lt_of_le ha' mem.2, mem.1, ?_⟩
  intro v hv
  rcases le_total v a with h | h
  · exact le_trans h mem.2
  · exact le_csSup bd ⟨hv,h⟩

/-- Integrated enstrophy and a peak control the cubic term in the H¹ bound. -/
theorem cubic_cost (z Z : ℝ) (hz : 0 ≤ z) (h : z ≤ Z) : z^3 ≤ Z^2*z := by
  have hd := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hz h 2) hz
  simpa [pow_succ] using hd

/-- Convert the stability estimate at first unit separation into a peak bound. -/
theorem peak (δ a b Z : ℝ) (hd : 0 < δ) (ha : 0 < a) (hz : 0 ≤ Z)
    (sep : 1 ≤ a * δ^2 * (1 + Z^2) * Real.exp (b*Z)) :
    2 * Real.log (1/δ) ≤ Real.log a + (b+2)*Z := by
  have hpoly : 1 + Z^2 ≤ Real.exp (2*Z) := by
    rw [two_mul, Real.exp_add]
    have h := Real.add_one_le_exp Z
    nlinarith [mul_self_le_mul_self (by linarith : 0 ≤ Z + 1) h]
  have he : 1 ≤ a * δ^2 * Real.exp ((b+2)*Z) := by
    rw [add_mul, add_comm (b*Z), Real.exp_add, ← mul_assoc]
    exact sep.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpoly (by positivity)) (by positivity))
  have hl := Real.log_le_log (by norm_num) he
  rw [Real.log_one, Real.log_mul (by positivity) (by positivity), Real.log_exp,
    Real.log_mul ha.ne' (by positivity), Real.log_pow] at hl
  rw [one_div, Real.log_inv]
  norm_num at hl
  linarith

/-- One wavevector cannot take more than the uniform Duhamel bound. -/
theorem one_mode (k ν v₀ v E F : ℝ) (hk : 1 ≤ k) (hn : 0 < ν) (hf : 0 ≤ F)
    (duhamel : k*v ≤ v₀ + k*(k*E + F)/(ν*k^2)) :
    k*v ≤ v₀ + (E+F)/ν := by
  have h : 0 < k := by linarith
  apply duhamel.trans
  apply add_le_add le_rfl
  field_simp
  nlinarith

/-- Any finite, even adaptively chosen, set carrying a fixed fraction of
peak gradient energy pays at least the logarithmic mode cost. -/
theorem mode_budget {ι : Type*} (S : Finset ι) (power : ι → ℝ)
    (δ a b Z θ M : ℝ) (hd : 0 < δ) (ha : 0 < a) (hb : 0 ≤ b) (hz : 0 ≤ Z)
    (ht : 0 < θ) (sep : 1 ≤ a * δ^2 * (1 + Z^2) * Real.exp (b*Z))
    (cap : ∀ k ∈ S, power k ≤ M^2) (keep : θ*Z ≤ ∑ k ∈ S, power k) :
    θ*(2*Real.log (1/δ) - Real.log a) ≤ (b+2) * S.card * M^2 := by
  have hsum : θ*Z ≤ (S.card : ℝ)*M^2 := by
    simpa using keep.trans (Finset.sum_le_sum cap)
  have hp := peak δ a b Z hd ha hz sep
  have h1 := mul_le_mul_of_nonneg_left hp ht.le
  have h2 := mul_le_mul_of_nonneg_left hsum (by linarith : 0 ≤ b+2)
  linarith

/-- The same separation bound can also be expressed in terms of the
time integral of squared enstrophy. The analytic estimate is an input. -/
theorem history (δ a b I : ℝ) (hd : 0 < δ) (ha : 0 < a)
    (sep : 1 ≤ a * δ^2 * Real.exp (b*I)) :
    2 * Real.log (1/δ) ≤ Real.log a + b*I := by
  have h := Real.log_le_log (by norm_num) sep
  rw [Real.log_one, Real.log_mul (by positivity) (by positivity), Real.log_exp,
    Real.log_mul ha.ne' (by positivity), Real.log_pow] at h
  rw [one_div, Real.log_inv]
  norm_num at h
  linarith

/-- Concentrating in a small region limits the share captured by a few
plane waves. The norm estimate here is supplied by Cauchy-Schwarz. -/
theorem concentrated (fraction residual volume : ℝ) (n : ℕ)
    (hr : residual ≤ fraction)
    (approx : fraction ≤ Real.sqrt (n*volume) + residual)
    (hv : 0 ≤ volume) :
    (fraction - residual)^2 ≤ n*volume := by
  have h : fraction - residual ≤ Real.sqrt (n*volume) := by linarith
  exact (pow_le_pow_left₀ (sub_nonneg.mpr hr) h 2).trans_eq
    (Real.sq_sqrt (by positivity))

end DeepThought.ViscosityEdge
