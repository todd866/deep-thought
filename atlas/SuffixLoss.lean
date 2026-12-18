import Mathlib

namespace DeepThought.SuffixLoss

/-- Directional witnesses force a small point in the closed convex set. -/
theorem smallMean (K : Set ℂ) (ne : K.Nonempty) (closed : IsClosed K)
    (cv : Convex ℝ K) (c : ℝ) (hc : 0 ≤ c)
    (witness : ∀ v : ℂ, ∃ z ∈ K, inner ℝ v z ≤ ‖v‖ * c) :
    ∃ v ∈ K, ‖v‖ ≤ c := by
  obtain ⟨v,hv,h⟩ := exists_norm_eq_iInf_of_complete_convex ne closed.isComplete cv 0
  obtain ⟨z,hz,upper⟩ := witness v
  have low := (norm_eq_iInf_iff_real_inner_le_zero cv hv).mp h z hz
  rw [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq] at low
  refine ⟨v,hv,?_⟩
  nlinarith [norm_nonneg v]

theorem cyclicCeiling {m : ℕ} (z : Fin m → ℂ) (a c : ℝ)
    (hz : ∀ i, ‖z i‖ ≤ c) (ha : a ≤ (∏ i, z i).re) :
    a ≤ c^m := by
  apply ha.trans
  apply (Complex.re_le_norm _).trans
  rw [norm_prod]
  simpa using Finset.prod_le_prod₀ (s := Finset.univ)
    (fun i _ => norm_nonneg (z i)) (fun i _ => hz i)

theorem strictLoss (x : ℝ) (hx : 0 < x) (hs : 0 ≤ Real.sin x)
    (k : ℕ) (hk : k ≠ 0) : (Real.sin x / x)^k < 1 := by
  exact pow_lt_one₀ (div_nonneg hs hx.le)
    ((div_lt_one hx).mpr (Real.sin_lt hx)) hk

/-- A lower bound on real products extends one factor at a time. -/
theorem convexify {m : ℕ} (S : Fin m → Set ℂ) (s : Finset (Fin m)) (a : ℝ)
    (z : Fin m → ℂ) (hz : ∀ i, z i ∈ closure (convexHull ℝ (S i))) (w : ℂ)
    (bound : ∀ f : Fin m → ℂ, (∀ i ∈ s, f i ∈ S i) → a ≤ (w * ∏ i ∈ s, f i).re) :
    a ≤ (w * ∏ i ∈ s, z i).re := by
  induction s using Finset.induction_on generalizing w with
  | empty => exact bound z (by simp)
  | @insert i t hi ih =>
    let L := Complex.reCLM.comp (ContinuousLinearMap.mul ℝ ℂ (w * ∏ j ∈ t, z j))
    have incl : S i ⊆ {x | a ≤ L x} := by
      intro x hx
      change a ≤ ((w * ∏ j ∈ t, z j) * x).re
      rw [mul_right_comm]
      apply ih
      intro f hf
      have h := bound (Function.update f i x) (by
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · simpa using hx
        · rw [Function.update_of_ne (show j ≠ i by grind)]
          exact hf j hj)
      rw [Finset.prod_insert hi, Function.update_self, ← mul_assoc] at h
      have eq : ∏ j ∈ t, Function.update f i x j = ∏ j ∈ t, f j :=
        Finset.prod_congr rfl (fun j hj => Function.update_of_ne (by grind) _ _)
      rwa [eq] at h
    have h := closure_minimal (convexHull_min incl
      (convex_halfSpace_ge L.toLinearMap.isLinear a))
      (isClosed_le continuous_const L.continuous) (hz i)
    change a ≤ ((w * ∏ j ∈ t, z j) * z i).re at h
    rwa [Finset.prod_insert hi, mul_comm (z i), ← mul_assoc]

theorem factorBound {m : ℕ} (S : Fin m → Set ℂ) (a c : ℝ) (hc : 0 ≤ c)
    (witness : ∀ i, ∀ v : ℂ, ∃ z ∈ S i, inner ℝ v z ≤ ‖v‖ * c)
    (bound : ∀ f : Fin m → ℂ, (∀ i, f i ∈ S i) → a ≤ (∏ i, f i).re) :
    a ≤ c^m := by
  have existsSmall (i : Fin m) : ∃ z ∈ closure (convexHull ℝ (S i)), ‖z‖ ≤ c := by
    have sub : S i ⊆ closure (convexHull ℝ (S i)) :=
      (subset_convexHull ℝ (S i)).trans subset_closure
    obtain ⟨x,hx,_⟩ := witness i 0
    apply smallMean _ ⟨x,sub hx⟩ isClosed_closure (convex_convexHull ℝ (S i)).closure c hc
    intro v
    obtain ⟨y,hy,h⟩ := witness i v
    exact ⟨y,sub hy,h⟩
  choose z hz small using existsSmall
  apply cyclicCeiling z a c small
  have h := convexify S Finset.univ a z hz 1 (by
    intro f hf
    simpa using bound f (fun i => hf i (Finset.mem_univ i)))
  simpa using h

end DeepThought.SuffixLoss
