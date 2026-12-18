import Mathlib

namespace DeepThought.QuarterGate

theorem minor (a b c d : ℝ) (ha : a ∈ Set.Icc (0:ℝ) (1/2))
    (hb : b ∈ Set.Icc (0:ℝ) (1/2)) (hc : c ∈ Set.Icc (0:ℝ) (1/2))
    (hd : d ∈ Set.Icc (0:ℝ) (1/2)) :
    |a*d - b*c| ≤ 1/4 := by
  have ad := mul_le_mul ha.2 hd.2 hd.1 (by norm_num)
  have bc := mul_le_mul hb.2 hc.2 hc.1 (by norm_num)
  exact abs_le.mpr ⟨by linarith [mul_nonneg ha.1 hd.1],
    by linarith [mul_nonneg hb.1 hc.1]⟩

theorem heavyVertex {ι : Type} [Fintype ι] (p f : ι → ℝ)
    (pos : ∀ i, 0 ≤ p i) (mass : ∑ i, p i = 1)
    (big : 1/4 < ∑ i, p i * f i) : ∃ i, 1/4 < f i := by
  by_contra! small
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => mul_le_mul_of_nonneg_left (small i) (pos i))
  rw [← Finset.sum_mul, mass] at h
  linarith

/-- Expansion of one majority row. The weights are 2p_j off the
majority column and 2p_k - 1 at the deterministic vertex. -/
theorem majorityExpansion {ι : Type} [Fintype ι] [DecidableEq ι]
    (p f : ι → ℝ) (k : ι) (mass : ∑ i, p i = 1) :
    ∑ i, p i * f i = (2*p k-1)*f k +
      ∑ i ∈ Finset.univ.erase k, (2*p i)*((f k + f i)/2) := by
  have h : ∑ i ∈ Finset.univ.erase k, p i = 1-p k := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ k), mass]
  rw [← Finset.add_sum_erase _ (fun i => p i * f i) (Finset.mem_univ k)]
  simp_rw [show ∀ i, 2*p i*((f k+f i)/2) = p i*f k+p i*f i by intro i; ring]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, h]
  ring

theorem horizon (d m : ℕ) (hd : 0 < d) (a : ℝ)
    (bound : (2*Real.sqrt d*a)^(2*d) ≤ (1/4:ℝ)^(d*m)) :
    2*Real.sqrt d*a ≤ (1/2:ℝ)^m := by
  by_contra! h
  have p := pow_lt_pow_left₀ h (by positivity) (show 2*d ≠ 0 by omega)
  rw [← pow_mul, show m*(2*d) = 2*(d*m) by ring, pow_mul] at p
  norm_num at p
  linarith

/-- The two row-expansion facts suffice for a unique replacement.
The exceptional term is the all-majority choice. -/
theorem rowChoice {ι κ : Type} [Fintype ι] [Fintype κ]
    (p f : ι → ℝ) (pos : ∀ i, 0 ≤ p i) (mass : ∑ i, p i = 1)
    (big : 1/4 < ∑ i, p i * f i)
    (expand : ∀ i j, i ≠ j → 1/4 < (f i + f j)/2 →
      ∃ (w g : κ → ℝ) (k : κ), (∀ t, 0 ≤ w t) ∧ (∑ t, w t) = 1 ∧
        (∑ t, w t * g t) = (f i + f j)/2 ∧
        (∀ t, t ≠ k → g t ≤ 1/4) ∧
        (1/4 < g k → f i ≤ 1/4 ∨ f j ≤ 1/4)) :
    ∃! i, 1/4 < f i := by
  obtain ⟨i,hi⟩ := heavyVertex p f pos mass big
  refine ⟨i,hi,?_⟩
  intro j hj
  by_contra h
  obtain ⟨w,g,k,hw,h1,he,other,last⟩ := expand j i h (by linarith)
  obtain ⟨t,ht⟩ := heavyVertex w g hw h1 (by rw [he]; linarith)
  have eq : t = k := by
    by_contra ne
    exact ht.not_ge (other t ne)
  subst t
  rcases last ht with bad | bad <;> linarith

theorem segment (a b t : ℝ) (ha : 1/4 < a) (hb : 1/4 < b)
    (ht : t ∈ Set.Icc (0:ℝ) 1) : 1/4 < (1-t)*a+t*b := by
  rcases le_total a b with h | h
  · nlinarith [ht.1]
  · nlinarith [ht.2]

end DeepThought.QuarterGate
