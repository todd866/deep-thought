import Mathlib

namespace DeepThought.ProfileWidth

open Finset
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {n d : ℕ}

/-- Subtracting arbitrary coefficients cannot beat orthogonal projection. -/
theorem capture (x : E) (basis : Fin d → E) (hb : Orthonormal ℝ basis)
    (c : Fin d → ℝ) :
    ‖x‖^2 - ‖x - ∑ j, c j • basis j‖^2 ≤ ∑ j, ‖⟪x, basis j⟫‖^2 := by
  rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq (∑ j, c j • basis j),
    hb.inner_sum, inner_sum]
  simp only [inner_smul_right, RCLike.conj_to_real, Real.norm_eq_abs,
    sq_abs]
  rw [← sub_sub, sub_sub_cancel, mul_sum, ← sum_sub_distrib]
  exact sum_le_sum fun j _ => by nlinarith [sq_nonneg (c j - ⟪x, basis j⟫)]

/-- The total captured squared length of an orthonormal family is at most
the dimension of the reconstruction space. -/
theorem trace_bound (h : Fin n → E) (hh : Orthonormal ℝ h)
    (basis : Fin d → E) (hb : Orthonormal ℝ basis) :
    ∑ i, ∑ j, ‖⟪h i, basis j⟫‖^2 ≤ (d : ℝ) := by
  rw [sum_comm]
  calc
    _ ≤ ∑ j, ‖basis j‖^2 := sum_le_sum fun j _ => hh.sum_inner_products_le (basis j)
    _ = _ := by simp [hb.norm_eq_one]

/-- Arbitrary coefficients may depend on the whole family. Each snapshot
is close to a different orthogonal unit witness. -/
theorem fixed_decoder (f h : Fin n → E) (hh : Orthonormal ℝ h)
    (basis : Fin d → E) (hb : Orthonormal ℝ basis) (c : Fin n → Fin d → ℝ)
    (ε η : ℝ) (close : ∀ i, ‖h i - f i‖ ≤ η)
    (fit : ∀ i, ‖f i - ∑ j, c i j • basis j‖ ≤ ε) :
    (n : ℝ) * (1 - (η+ε)^2) ≤ d := by
  have per (i : Fin n) : 1 - (η+ε)^2 ≤ ∑ j, ‖⟪h i, basis j⟫‖^2 := by
    have ht : ‖h i - ∑ j, c i j • basis j‖ ≤ η+ε := by
      rw [← dist_eq_norm]
      apply (dist_triangle _ (f i) _).trans
      simp only [dist_eq_norm]
      exact add_le_add (close i) (fit i)
    apply le_trans _ (capture (h i) basis hb (c i))
    rw [hh.norm_eq_one i, one_pow]
    exact sub_le_sub_left (pow_le_pow_left₀ (norm_nonneg _) ht 2) 1
  have ht := (sum_le_sum (s := univ) (fun i _ => per i)).trans (trace_bound h hh basis hb)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at ht
  exact ht

/-- A finite cover of the latent ball gives a finite list of reconstruction
vectors, even when the decoder is nonlinear. -/
theorem net_transfer {X Y : Type*} [MetricSpace X] [MetricSpace Y] (decode : X → Y)
    (L r ε : ℝ) (hl : 0 ≤ L) (lip : ∀ v w, dist (decode v) (decode w) ≤ L * dist v w)
    (f : Y) (v w : X) (fit : dist f (decode v) ≤ ε) (near : dist v w ≤ r) :
    dist f (decode w) ≤ ε + L*r := by
  exact (dist_triangle _ (decode v) _).trans
    (add_le_add fit ((lip v w).trans (mul_le_mul_of_nonneg_left near hl)))

/-- A finite list can span at most one direction per description. -/
theorem word_span (decode : Fin d → E) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range decode)) ≤ d := by
  simpa [Set.finrank] using (finrank_range_le_card (R := ℝ) decode)

/-- A nonlinear decoder cannot escape the trace bound if the outputs on
a latent net can be expressed in a small linear space. -/
theorem latent_budget {X : Type*} [MetricSpace X]
    (f h : Fin n → E) (hh : Orthonormal ℝ h) (decode : X → E)
    (v w : Fin n → X) (ε η L r : ℝ) (hl : 0 ≤ L)
    (close : ∀ i, ‖h i - f i‖ ≤ η)
    (lip : ∀ x y, dist (decode x) (decode y) ≤ L * dist x y)
    (fit : ∀ i, dist (f i) (decode (v i)) ≤ ε) (near : ∀ i, dist (v i) (w i) ≤ r)
    (basis : Fin d → E) (hb : Orthonormal ℝ basis) (c : Fin n → Fin d → ℝ)
    (represent : ∀ i, decode (w i) = ∑ j, c i j • basis j) :
    (n : ℝ) * (1 - (η + (ε + L*r))^2) ≤ d := by
  apply fixed_decoder f h hh basis hb c _ _ close
  intro i
  rw [← represent i, ← dist_eq_norm]
  exact net_transfer decode L r ε hl lip _ _ _ (fit i) (near i)

/-- A model state that is identical on two snapshots must incur error
at least half their distance on one of them. -/
theorem shared_readout {Y : Type*} [MetricSpace Y] (x y z : Y) (ε : ℝ) (apart : 2*ε < dist x y) :
    ε < dist x z ∨ ε < dist y z := by
  by_contra! h
  linarith [dist_triangle x z y, dist_comm y z, h.1, h.2]

/-- The cubic spatial budget at a scale halving is eight times larger. -/
theorem octaves (b : ℕ) : ((2:ℕ)^b)^3 = 2^(3*b) := by
  rw [← pow_mul, Nat.mul_comm]

end DeepThought.ProfileWidth
