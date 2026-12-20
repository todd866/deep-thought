import Mathlib

namespace DeepThought.ComplexMix
open Complex
noncomputable section

def component (r m p : ℝ) := (p^2-r^2-m^2)/(2*r)

lemma squareError (a b M ε : ℝ) (h : |a-b| ≤ ε)
    (hu : a+b ≤ M) (hl : -M ≤ a+b) :
    |a^2-b^2| ≤ ε*M := by
  rw [show a^2-b^2 = (a-b)*(a+b) by ring,abs_mul]
  exact mul_le_mul h (abs_le.mpr ⟨hl,hu⟩) (abs_nonneg _) ((abs_nonneg _).trans h)

theorem coordinate (A r m p ε : ℝ) (z : ℂ) (he : 0 ≤ ε) (hr : 7*ε < r)
    (ha : 0 ≤ A) (hm : m ≤ r) (er : |r-A| ≤ ε) (em : |m-‖z‖| ≤ ε)
    (ep : |p-‖(A:ℂ)+z‖| ≤ ε) :
    |component r m p-z.re| ≤ 79/14*ε := by
  have R : 0 < r := by linarith
  have nz := norm_nonneg z
  have np := norm_nonneg ((A:ℂ)+z)
  have tr : ‖(A:ℂ)+z‖ ≤ A + ‖z‖ := by
    simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha] using norm_add_le (A:ℂ) z
  obtain ⟨al,au⟩ := abs_le.mp er
  obtain ⟨ml,mu⟩ := abs_le.mp em
  obtain ⟨pl,pu⟩ := abs_le.mp ep
  have a := squareError r A (2*r+ε) ε er (by linarith) (by linarith)
  have b := squareError m ‖z‖ (2*r+ε) ε em (by linarith) (by linarith)
  have g := squareError p ‖(A:ℂ)+z‖ (4*r+5*ε) ε ep (by linarith) (by linarith)
  have pol : ‖(A:ℂ)+z‖^2 = A^2+‖z‖^2+2*A*z.re := by
    simp only [Complex.sq_norm,Complex.normSq_apply,add_re,add_im,ofReal_re,ofReal_im]
    ring
  have h : |(r-A)*z.re| ≤ ε*(r+ε) := by
    rw [abs_mul]
    exact mul_le_mul er ((Complex.abs_re_le_norm z).trans (by linarith)) (abs_nonneg _) he
  obtain ⟨a1,a2⟩ := abs_le.mp a
  obtain ⟨b1,b2⟩ := abs_le.mp b
  obtain ⟨g1,g2⟩ := abs_le.mp g
  obtain ⟨h1,h2⟩ := abs_le.mp h
  unfold component
  rw [abs_le]
  have u := mul_le_mul_of_nonneg_left hr.le he
  constructor <;> field_simp <;> linarith

def decode (r m p q ε : ℝ) : ℂ :=
  if r ≤ 7*ε then 0 else ⟨component r m p,component r m q⟩

theorem complexError (A r m p q ε : ℝ) (z : ℂ) (he : 0 ≤ ε) (ha : 0 ≤ A)
    (hm : m ≤ r) (er : |r-A| ≤ ε) (em : |m-‖z‖| ≤ ε)
    (ep : |p-‖(A:ℂ)+z‖| ≤ ε) (eq : |q-‖(A:ℂ)-z*I‖| ≤ ε) :
    ‖decode r m p q ε - z‖ ≤ 8*ε := by
  unfold decode
  split
  · rename_i h
    rw [zero_sub,norm_neg]
    linarith [(abs_le.mp em).1]
  · rename_i h
    have a := coordinate A r m p ε z he (lt_of_not_ge h) ha hm er em ep
    have b := coordinate A r m q ε (-(z*I)) he (lt_of_not_ge h) ha hm er
      (by simpa using em) (by simpa [sub_eq_add_neg] using eq)
    simp only [neg_re,mul_I_re,neg_neg] at b
    have a2 := pow_le_pow_left₀ (abs_nonneg _) a 2
    have b2 := pow_le_pow_left₀ (abs_nonneg _) b 2
    rw [sq_abs] at a2 b2
    apply le_of_sq_le_sq _ (by positivity)
    simp only [Complex.sq_norm,Complex.normSq_apply,sub_re,sub_im]
    nlinarith [sq_nonneg ε]

lemma reference (x : ℂ) : ∃ u : ℂ, ‖u‖ = 1 ∧ u*x = (‖x‖ : ℂ) := by
  by_cases h : x = 0
  · exact ⟨1,by simp,by simp [h]⟩
  exact ⟨(‖x‖ : ℂ)/x,by simp [Complex.norm_real,
    norm_ne_zero_iff.mpr h],div_mul_cancel₀ _ h⟩

variable {ι : Type}

def output [DecidableEq ι] (h : ι) (m p q : ι → ℝ) (ε : ℝ) (i : ι) : ℂ :=
  if i = h then (m h : ℂ) else decode (m h) (m i) (p i) (q i) ε

theorem adaptive [DecidableEq ι] (x : ι → ℂ) (h : ι) (m p q : ι → ℝ) (ε : ℝ)
    (he : 0 ≤ ε) (best : ∀ i, m i ≤ m h) (single : ∀ i, |m i-‖x i‖| ≤ ε)
    (first : ∀ i, i ≠ h → |p i-‖x h+x i‖| ≤ ε)
    (second : ∀ i, i ≠ h → |q i-‖x h-x i*I‖| ≤ ε) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ i, ‖output h m p q ε i - u*x i‖ ≤ 8*ε := by
  obtain ⟨u,hu,r⟩ := reference (x h)
  refine ⟨u,hu,?_⟩
  intro i
  unfold output
  split
  · rename_i e
    subst i
    rw [r,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    linarith [single h]
  · rename_i hi
    apply complexError ‖x h‖ _ _ _ _ _ _ he (norm_nonneg _) (best i) (single h)
    · simpa [norm_mul,hu] using single i
    · rw [← r,← mul_add,norm_mul,hu,one_mul]
      exact first i hi
    · rw [← r,mul_assoc,← mul_sub,norm_mul,hu,one_mul]
      exact second i hi

theorem realBlind (a b : ℝ) :
    ‖(a:ℂ)*1 + (b:ℂ)*I‖ = ‖(a:ℂ)*1 + (b:ℂ)*(-I)‖ := by
  rw [← Complex.norm_conj ((a:ℂ)*1 + (b:ℂ)*I)]
  simp

theorem quarterTurn : ‖(1:ℂ)-I*I‖ = 2 ∧ ‖(1:ℂ)-(-I)*I‖ = 0 := by
  rw [neg_mul,I_mul_I]
  norm_num

-- If one reconstruction fits both indistinguishable inputs up to independent
-- global phases, at least one complex-coordinate error is at least sqrt(1/2).
theorem ambiguity (u v a b : ℂ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (δ : ℝ) (e₁ : ‖a-u‖ ≤ δ) (e₂ : ‖a-v‖ ≤ δ)
    (e₃ : ‖b-u*I‖ ≤ δ) (e₄ : ‖b-v*(-I)‖ ≤ δ) : 1 ≤ 2*δ^2 := by
  have p : ‖u-v‖ ≤ 2*δ := by
    have h := norm_sub_le_norm_sub_add_norm_sub u a v
    rw [norm_sub_rev u a] at h
    linarith
  have q : ‖u+v‖ ≤ 2*δ := by
    have h := norm_sub_le_norm_sub_add_norm_sub (u*I) b (v*(-I))
    rw [norm_sub_rev (u*I) b,show u*I-v*(-I)=(u+v)*I by ring,norm_mul,norm_I,mul_one] at h
    linarith
  have r : ‖u-v‖^2+‖u+v‖^2 = 4 := by
    have h : ‖u-v‖^2+‖u+v‖^2 = 2*‖u‖^2+2*‖v‖^2 := by
      simp only [Complex.sq_norm,normSq_apply,sub_re,sub_im,add_re,add_im]
      ring
    rw [h,hu,hv]
    norm_num
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) p 2,pow_le_pow_left₀ (norm_nonneg _) q 2]

theorem phaseInvisible (u x y : ℂ) (hu : ‖u‖ = 1) :
    ‖u*x‖ = ‖x‖ ∧ ‖u*x+u*y‖ = ‖x+y‖ ∧ ‖u*x-u*y*I‖ = ‖x-y*I‖ := by
  rw [← mul_add, mul_assoc u y I, ← mul_sub]
  simp only [norm_mul,hu,one_mul,and_self]

end
end DeepThought.ComplexMix
