import PhasePool
namespace DeepThought.PhaseNearLock
open DeepThought.PhasePool DeepThought.PhaseMargin DeepThought.PhaseWindow
noncomputable section
variable {ι : Type} [Fintype ι]

def slope (k x : ℝ) := if 0 ≤ x then k else -k

theorem deviation {k d s x y : ℝ} (early : |y| ≤ k*s) (late : |x-y| ≤ k*(d-s)) :
    |y-slope k x*s| ≤ k*d-|x| := by
  unfold slope
  split
  · rename_i h
    rw [abs_of_nonneg h,abs_le]
    constructor <;> linarith [(abs_le.mp early).2,(abs_le.mp late).2]
  · rename_i h
    rw [abs_of_neg (lt_of_not_ge h),abs_le]
    constructor <;> linarith [(abs_le.mp early).1,(abs_le.mp late).1]

theorem budget (k x y : Modes ι) (d s : ℝ) (hd : 0 ≤ d)
    (nn : ∀ i, 0 ≤ k i) (reach : ∀ i, |x i| ≤ k i*d)
    (early : ∀ i, |y i| ≤ k i*s) (late : ∀ i, |x i-y i| ≤ k i*(d-s)) :
    (∑ i, (y i-slope (k i) (x i)*s)^2) ≤
      (∑ i, k i*d*|y i-slope (k i) (x i)*s|) ∧
    (∑ i, k i*d*|y i-slope (k i) (x i)*s|) ≤ (‖k‖*d)^2-‖x‖^2 := by
  constructor
  · apply Finset.sum_le_sum
    intro i _
    have h := deviation (early i) (late i)
    nlinarith [mul_le_mul_of_nonneg_right (h.trans (sub_le_self _ (abs_nonneg _)))
      (abs_nonneg (y i-slope (k i) (x i)*s)),sq_abs (y i-slope (k i) (x i)*s)]
  · simp only [mul_pow,EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs,Finset.sum_mul,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro i _
    have h := deviation (early i) (late i)
    nlinarith [mul_le_mul_of_nonneg_left h (mul_nonneg (nn i) hd),
      mul_le_mul_of_nonneg_right (reach i) (abs_nonneg (x i)),sq_abs (x i)]

theorem near (V : C(Domain,ℂ)) (H : Domain → Modes ι)
    (k : Modes ι) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (small : b ≤ 1)
    (pool : b*‖k‖ = 2) (nn : ∀ i, 0 ≤ k i)
    (start : ∀ z, V (0,z) = 1) (finish : ∀ z, V (1,z) = (z:ℂ))
    (energy : ∀ p, ‖V p‖^2 + ‖H p‖^2 = 1)
    (speed : ∀ z (s t : unitInterval), a*‖V (s,z)-V (t,z)‖ ≤ 2*|(s:ℝ)-t| ∧
      ∀ i, |H (s,z) i-H (t,z) i| ≤ k i*|(s:ℝ)-t|) :
    ∃ (z : Circle) (u : unitInterval) (m : ι → ℝ), (u = 0 ∨ u = 1) ∧
      (∀ i, |m i| = k i) ∧ ∀ t : unitInterval, |(t:ℝ)-u| ≤ b^2/2 →
      let s := |(t:ℝ)-u|
      (∑ i, (H (t,z) i-m i*s)^2) ≤ (∑ i, k i*(b^2/2)*|H (t,z) i-m i*s|) ∧
      (∑ i, k i*(b^2/2)*|H (t,z) i-m i*s|) ≤ b^2 + ((1-b^2)/a)^2 - 1 := by
  have sp : Speed V (2/a) := by
    intro z s t
    rw [div_mul_eq_mul_div,le_div_iff₀ ha,mul_comm]
    exact (speed z s t).1
  obtain ⟨_,z,c,e,_⟩ := window V (2/a) 0 start (by simp [finish]) (by norm_num) sp
  obtain ⟨u,hu,short⟩ : ∃ u : unitInterval, (u = 0 ∨ u = 1) ∧ |(c:ℝ)-u| ≤ 1/2 := by
    rcases le_total (c:ℝ) (1/2) with l|l
    · exact ⟨0,.inl rfl,by simpa [abs_of_nonneg c.property.1] using l⟩
    · refine ⟨1,.inr rfl,?_⟩
      change |(c:ℝ)-1| ≤ 1/2
      rw [abs_of_nonpos (sub_nonpos.mpr c.property.2)]; linarith
  have one : ‖V (u,z)‖ = 1 := by rcases hu with rfl|rfl <;> simp [start,finish]
  have h0 : H (u,z) = 0 := by
    have h := energy (u,z)
    rw [one] at h
    exact norm_eq_zero.mp (by nlinarith)
  have hc : ‖H (c,z)‖ = 1 := by
    have h := energy (c,z)
    rw [e,norm_zero] at h
    nlinarith [norm_nonneg (H (c,z))]
  have r := radial k (H (c,z)) (H (u,z)) _ (abs_nonneg _) (speed z c u).2
  rw [hc,h0,norm_zero,sub_zero,abs_one] at r
  have lo : b^2/2 ≤ |(c:ℝ)-u| := by
    have t := mul_le_mul_of_nonneg_left r hb.le
    rw [← mul_assoc,pool] at t
    nlinarith
  let d := b^2/2
  have dn : 0 ≤ d := by unfold d; positivity
  obtain ⟨w,wu,seg⟩ : ∃ w : unitInterval, |(w:ℝ)-u| = d ∧
      ∀ t : unitInterval, |(w:ℝ)-t| = |d - abs ((t:ℝ)-u)| := by
    rcases hu with rfl|rfl
    · refine ⟨⟨d,⟨dn,by unfold d; nlinarith⟩⟩,by simp [abs_of_nonneg dn],?_⟩
      intro t; simp [abs_of_nonneg t.property.1]
    · refine ⟨⟨1-d,⟨by unfold d; nlinarith,by linarith⟩⟩,?_,?_⟩
      · change |1-d-1| = d
        rw [show 1-d-1 = -d by ring,abs_neg,abs_of_nonneg dn]
      · intro t
        change |1-d-(t:ℝ)| = |d - abs ((t:ℝ)-1)|
        rw [abs_of_nonpos (sub_nonpos.mpr t.property.2),abs_sub_comm d]
        congr 1; ring
  have cap (t : unitInterval) (i : ι) : |H (t,z) i| ≤ k i*|(t:ℝ)-u| := by
    simpa only [h0,PiLp.zero_apply,sub_zero] using (speed z t u).2 i
  have vis := (speed z w c).1
  rw [e,sub_zero,seg,abs_of_nonpos (sub_nonpos.mpr lo)] at vis
  have v : ‖V (w,z)‖ ≤ (1-b^2)/a := by
    rw [le_div_iff₀ ha]; linarith
  refine ⟨z,u,fun i => slope (k i) (H (w,z) i),hu,?_,?_⟩
  · intro i; simp only [slope]; split <;> simp [abs_of_nonneg (nn i)]
  intro t ht
  change |(t:ℝ)-u| ≤ d at ht
  have q := budget k (H (w,z)) (H (t,z)) d _ dn nn
    (by simpa only [wu] using cap w) (cap t)
    (by intro i; simpa only [seg,abs_of_nonneg (sub_nonneg.mpr ht)] using (speed z w t).2 i)
  refine ⟨q.1,q.2.trans ?_⟩
  rw [show ‖k‖*d = b by unfold d; linear_combination b/2*pool]
  linarith [energy (w,z),pow_le_pow_left₀ (norm_nonneg _) v 2]

theorem eightMean (V : C(Domain,ℂ)) (H : Domain → Modes (Fin 8))
    (start : ∀ z, V (0,z) = 1) (finish : ∀ z, V (1,z) = (z:ℂ))
    (energy : ∀ p, ‖V p‖^2 + ‖H p‖^2 = 1)
    (speed : ∀ z (s t : unitInterval), ‖V (s,z)-V (t,z)‖ ≤ 3*|(s:ℝ)-t| ∧
      ∀ i, |H (s,z) i-H (t,z) i| ≤ |(s:ℝ)-t|) :
    ∃ (z : Circle) (u : unitInterval) (m : Fin 8 → ℝ), (u = 0 ∨ u = 1) ∧
      (∀ i, |m i| = 1) ∧ ∀ t : unitInterval, |(t:ℝ)-u| ≤ 1/4 →
      (∑ i, |H (t,z) i-m i*abs ((t:ℝ)-u)|)/8 ≤ 1/32 := by
  let k : Modes (Fin 8) := WithLp.toLp 2 (fun _ => (1:ℝ))
  have ki (i : Fin 8) : k i = 1 := rfl
  have sq : ‖k‖^2 = 8 := by simp [EuclideanSpace.norm_sq_eq,ki]
  let b := Real.sqrt (1/2)
  have bs : b^2 = 1/2 := Real.sq_sqrt (by norm_num)
  have bp : 0 < b := by unfold b; positivity
  have eq : b*‖k‖ = 2 := by
    have f : (b*‖k‖)^2 = 4 := by rw [mul_pow,bs,sq]; norm_num
    nlinarith [mul_nonneg bp.le (norm_nonneg k)]
  obtain ⟨z,u,m,hu,hm,h⟩ := near V H k (2/3) b (by norm_num) bp (by nlinarith) eq
    (by intro i; rw [ki]; norm_num) start finish energy (by
      intro z s t
      exact ⟨by linarith [(speed z s t).1],fun i => by rw [ki,one_mul]; exact (speed z s t).2 i⟩)
  refine ⟨z,u,m,hu,hm,?_⟩
  intro t ht
  have q := (h t (by rw [bs]; linarith)).2
  simp only [ki,one_mul,bs,← Finset.mul_sum] at q
  linarith
end
end DeepThought.PhaseNearLock
