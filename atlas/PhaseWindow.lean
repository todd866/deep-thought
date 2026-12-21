import PhaseMargin
namespace DeepThought.PhaseWindow
open DeepThought.PhaseMargin
noncomputable section

def Speed (V : C(Domain,ℂ)) (L : ℝ) : Prop :=
  ∀ z (s t : unitInterval), ‖V (s,z) - V (t,z)‖ ≤ L * |(s:ℝ)-t|

theorem window (V : C(Domain,ℂ)) (L ε : ℝ)
    (start : ∀ z, V (0,z) = 1) (finish : ∀ z : Circle, ‖V (1,z) - (z:ℂ)‖ ≤ ε)
    (small : ε ≤ 1) (speed : Speed V L) :
    2 - ε ≤ L ∧ ∃ (z : Circle) (c : unitInterval), V (c,z) = 0 ∧
      1 ≤ L * c ∧ 1 - ε ≤ L * (1 - (c:ℝ)) ∧
      ∀ t : unitInterval, ‖V (t,z)‖ ≤ L * |(t:ℝ)-c| := by
  have zero : ∃ p, V p = 0 := by
    by_contra! h
    obtain ⟨z,e⟩ := margin V (by simp [start]) h
    linarith [finish z,norm_pos_iff.mpr (h (1,z))]
  obtain ⟨⟨c,z⟩,e⟩ := zero
  have cap (t : unitInterval) : ‖V (t,z)‖ ≤ L * |(t:ℝ)-c| := by
    simpa only [e,sub_zero] using speed z t c
  have left := cap 0
  have right := cap 1
  simp only [start,norm_one,(show ((0:unitInterval):ℝ) = 0 from rfl),zero_sub,abs_neg,abs_of_nonneg c.property.1] at left
  rw [(show ((1:unitInterval):ℝ) = 1 from rfl),abs_of_nonneg (sub_nonneg.mpr c.property.2)] at right
  have a := norm_sub_le (V (1,z)) (V (1,z) - (z:ℂ))
  rw [sub_sub_cancel,Circle.norm_coe] at a
  have b : 1 - ε ≤ L * (1 - (c:ℝ)) := by linarith [finish z]
  exact ⟨by linarith, z,c,e,left,b,cap⟩

def chord : C(Domain,ℂ) := ⟨fun p => 1 + (p.1:ℝ) * ((p.2:ℂ)-1),by fun_prop⟩

theorem chordSpeed : Speed chord 2 := by
  intro z s t
  have h : chord (s,z) - chord (t,z) = (((s:ℝ)-t:ℝ):ℂ) * ((z:ℂ)-1) := by
    simp only [chord,ContinuousMap.coe_mk,Complex.ofReal_sub]; ring
  rw [h,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_comm]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  simpa [one_add_one_eq_two] using (norm_sub_le (z:ℂ) 1)

theorem profile (t : unitInterval) (z : Circle) :
    |1 - 2*(t:ℝ)| = ‖chord (t,-1)‖ ∧ ‖chord (t,-1)‖ ≤ ‖chord (t,z)‖ ∧
    ‖chord (t,z)‖ ≤ 1 := by
  have a : chord (t,-1) = ((1 - 2*(t:ℝ):ℝ):ℂ) := by
    simp [chord]; ring
  rw [a,Complex.norm_real,Real.norm_eq_abs]
  have b : chord (t,z) = (((1-(t:ℝ)):ℝ):ℂ) + (t:ℝ)*(z:ℂ) := by
    simp [chord]; ring
  rw [b]
  have l := abs_norm_sub_norm_le (((1-(t:ℝ)):ℝ):ℂ) (-((t:ℝ)*(z:ℂ)))
  have u := norm_add_le (((1-(t:ℝ)):ℝ):ℂ) ((t:ℝ)*(z:ℂ))
  simp only [sub_neg_eq_add,norm_neg,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    Circle.norm_coe,mul_one,abs_of_nonneg t.property.1,abs_of_nonneg (sub_nonneg.mpr t.property.2)] at l u
  rw [show 1 - (t:ℝ) - t = 1 - 2*(t:ℝ) by ring] at l
  exact ⟨rfl,l,by linarith⟩

theorem duration (V : C(Domain,ℂ)) (L ε r : ℝ)
    (start : ∀ z, V (0,z) = 1) (finish : ∀ z : Circle, ‖V (1,z) - (z:ℂ)‖ ≤ ε)
    (he : 0 ≤ ε) (hr : 0 ≤ r) (budget : r + ε ≤ 1) (speed : Speed V L) :
    ∃ (z : Circle) (c : ℝ), Set.Icc (c-r/L) (c+r/L) ⊆ Set.Icc (0:ℝ) 1 ∧
      ∀ t : unitInterval, (t:ℝ) ∈ Set.Icc (c-r/L) (c+r/L) → ‖V (t,z)‖ ≤ r := by
  obtain ⟨bound,z,c,_,a,b,k⟩ := window V L ε start finish (by linarith) speed
  have pos : 0 < L := by linarith
  have l : r/L ≤ c := (div_le_iff₀ pos).mpr (by linarith)
  have u : r/L ≤ 1 - (c:ℝ) := (div_le_iff₀ pos).mpr (by linarith)
  refine ⟨z,c,Set.Icc_subset_Icc (by linarith) (by linarith),?_⟩
  intro t ht
  apply (k t).trans
  rw [mul_comm,← le_div_iff₀ pos,abs_le]
  constructor <;> linarith [ht.1,ht.2]

theorem rigidity (V : C(Domain,ℂ)) (start : V (0,-1) = 1) (finish : V (1,-1) = -1)
    (speed : Speed V 2) (t : unitInterval) :
    V (t,-1) = ((1-2*(t:ℝ):ℝ):ℂ) := by
  have l := speed (-1) t 0
  have u := speed (-1) t 1
  rw [start,(show ((0:unitInterval):ℝ) = 0 from rfl),sub_zero,abs_of_nonneg t.property.1] at l
  rw [finish,(show ((1:unitInterval):ℝ) = 1 from rfl),abs_of_nonpos (sub_nonpos.mpr t.property.2)] at u
  have a := pow_le_pow_left₀ (norm_nonneg _) l 2
  have b := pow_le_pow_left₀ (norm_nonneg _) u 2
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply] at a b
  simp only [Complex.sub_re,Complex.sub_im,Complex.neg_re,Complex.neg_im,Complex.one_re,
    Complex.one_im] at a b
  have e : (V (t,-1)).re = 1 - 2*(t:ℝ) := by
    have h := Complex.abs_re_le_norm (V (t,-1) - 1)
    have g := Complex.abs_re_le_norm (V (t,-1) - -1)
    have f := abs_le.mp (h.trans l)
    have j := abs_le.mp (g.trans u)
    simp only [Complex.sub_re,Complex.one_re,Complex.neg_re] at f j
    linarith
  rw [e] at a
  apply Complex.ext
  · exact e
  · simp only [Complex.ofReal_im]; nlinarith [sq_nonneg (V (t,-1)).im]


theorem hiddenProfile (V : C(Domain,ℂ)) (start : V (0,-1) = 1) (finish : V (1,-1) = -1)
    (speed : Speed V 2) (h : unitInterval → ℝ)
    (conserve : ∀ t, ‖V (t,-1)‖^2 + h t ^ 2 = 1) (t : unitInterval) :
    h t ^ 2 = 4*(t:ℝ)*(1-t) := by
  have e := conserve t
  rw [rigidity V start finish speed,Complex.norm_real,Real.norm_eq_abs,sq_abs] at e
  linarith

theorem noFiniteRamp (V : C(Domain,ℂ)) (start : V (0,-1) = 1) (finish : V (1,-1) = -1)
    (speed : Speed V 2) (h : unitInterval → ℝ)
    (conserve : ∀ t, ‖V (t,-1)‖^2 + h t ^ 2 = 1) (K : ℝ) :
    ∃ t : unitInterval, K * (t:ℝ) < |h t| := by
  let t : unitInterval := ⟨1/(K^2+2),by
    constructor
    · positivity
    · exact (div_le_iff₀ (by positivity : 0 < K^2+2)).mpr (by nlinarith [sq_nonneg K])⟩
  have pos : 0 < (t:ℝ) := by change 0 < 1/(K^2+2); positivity
  have prod : (t:ℝ)*(K^2+2) = 1 := div_mul_cancel₀ 1 (by positivity)
  have strict : (K*(t:ℝ))^2 < h t ^ 2 := by
    rw [hiddenProfile V start finish speed h conserve]
    have a : K^2*(t:ℝ) < 4*(1-(t:ℝ)) := by nlinarith [mul_nonneg (sq_nonneg K) pos.le]
    nlinarith [mul_lt_mul_of_pos_left a pos]
  refine ⟨t,?_⟩
  by_contra! bad
  have q := pow_le_pow_left₀ (abs_nonneg _) bad 2
  rw [sq_abs] at q
  exact (not_le.mpr strict) q

theorem attainable : (∀ z, chord (0,z) = 1) ∧ (∀ z, chord (1,z) = (z:ℂ)) ∧
    Continuous (fun p : Domain => Real.sqrt (1 - ‖chord p‖^2)) ∧
    ∀ p : Domain, ‖chord p‖^2 + Real.sqrt (1 - ‖chord p‖^2)^2 = 1 := by
  refine ⟨by simp [chord],by simp [chord],by fun_prop,?_⟩
  rintro ⟨t,z⟩
  rw [Real.sq_sqrt (by nlinarith [(profile t z).2.2,norm_nonneg (chord (t,z))])]
  ring
end
end DeepThought.PhaseWindow
