import PhasePool
namespace DeepThought.PhaseLock
open DeepThought.PhasePool DeepThought.PhaseMargin DeepThought.PhaseWindow
noncomputable section
variable {ι : Type} [Fintype ι]

theorem saturate (x k : Modes ι) (t : ℝ)
    (caps : ∀ i, |x i| ≤ k i*t) (tight : ‖x‖^2 = (‖k‖*t)^2) :
    ∀ i, |x i| = k i*t := by
  have le (i) : |x i|^2 ≤ (k i*t)^2 := pow_le_pow_left₀ (abs_nonneg _) (caps i) 2
  have eq : ∑ i, |x i|^2 = ∑ i, (k i*t)^2 := by
    simpa [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,mul_pow,Finset.sum_mul] using tight
  intro i
  by_contra ne
  have lt := lt_of_le_of_ne (caps i) ne
  have h : |x i|^2 < (k i*t)^2 := by nlinarith [abs_nonneg (x i)]
  exact (Finset.sum_lt_sum (s := Finset.univ) (fun j _ => le j)
    ⟨i,Finset.mem_univ _,h⟩).ne eq

theorem edge (V : unitInterval → ℂ) (H : unitInterval → Modes ι)
    (k : Modes ι) (a b : ℝ) (ha : 0 < a) (_hb : 0 < b)
    (unit : a^2+b^2 = 1) (pool : b*‖k‖ = 2)
    (energy : ∀ t, ‖V t‖^2 + ‖H t‖^2 = 1)
    (speed : ∀ s t, a*‖V s-V t‖ ≤ 2*|(s:ℝ)-t| ∧
      ∀ i, |H s i-H t i| ≤ k i*|(s:ℝ)-t|)
    (u c : unitInterval) (start : ‖V u‖ = 1) (zero : V c = 0)
    (short : |(c:ℝ)-u| ≤ 1/2) :
    |(c:ℝ)-u| = 1/2 ∧
    ∃ w : unitInterval, |(w:ℝ)-u| = b^2/2 ∧ ∀ i, |H w i| = k i*(b^2/2) := by
  have h0 : H u = 0 := by
    have e := energy u
    rw [start] at e
    exact norm_eq_zero.mp (by nlinarith)
  let w : unitInterval := ⟨a^2*(u:ℝ)+b^2*(c:ℝ),by
    constructor
    · exact add_nonneg (mul_nonneg (sq_nonneg _) u.property.1) (mul_nonneg (sq_nonneg _) c.property.1)
    · nlinarith [mul_le_mul_of_nonneg_left u.property.2 (sq_nonneg a),
        mul_le_mul_of_nonneg_left c.property.2 (sq_nonneg b)]⟩
  let d := |(c:ℝ)-u|
  have dn : 0 ≤ d := abs_nonneg _
  have wu : |(w:ℝ)-u| = b^2*d := by
    rw [show (w:ℝ)-u = b^2*((c:ℝ)-u) by dsimp [w]; linear_combination (u:ℝ)*unit,
      abs_mul,abs_of_nonneg (sq_nonneg b)]
  have wc : |(w:ℝ)-c| = a^2*d := by
    rw [show (w:ℝ)-c = a^2*((u:ℝ)-c) by dsimp [w]; linear_combination (c:ℝ)*unit,
      abs_mul,abs_of_nonneg (sq_nonneg a),abs_sub_comm]
  have v := (speed w c).1
  rw [zero,sub_zero,wc] at v
  have vlim : ‖V w‖ ≤ 2*a*d := by apply le_of_mul_le_mul_left _ ha; linarith
  have h := radial k (H w) (H u) _ (abs_nonneg _) (speed w u).2
  rw [h0,norm_zero,sub_zero,abs_of_nonneg (norm_nonneg _),wu] at h
  have kp : ‖k‖*(b^2*d) = 2*b*d := by linear_combination b*d*pool
  rw [kp] at h
  have f := pow_le_pow_left₀ (norm_nonneg _) vlim 2
  have g := pow_le_pow_left₀ (norm_nonneg _) h 2
  have total : (2*a*d)^2 + (2*b*d)^2 = 4*d^2 := by linear_combination 4*d^2*unit
  have mid : d = 1/2 := by
    change d ≤ 1/2 at short
    nlinarith [energy w]
  refine ⟨mid,w,by rw [wu,mid]; ring,?_⟩
  have sat := saturate (H w) k (b^2*d) (by
    intro i
    simpa only [h0,PiLp.zero_apply,sub_zero,wu] using (speed w u).2 i)
    (by rw [kp]; nlinarith [energy w])
  rw [mid] at sat
  simpa [div_eq_mul_inv] using sat

theorem forced (V : C(Domain,ℂ)) (H : Domain → Modes ι)
    (k : Modes ι) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (unit : a^2+b^2 = 1) (pool : b*‖k‖ = 2)
    (start : ∀ z, V (0,z) = 1) (finish : ∀ z, V (1,z) = (z:ℂ))
    (energy : ∀ p, ‖V p‖^2 + ‖H p‖^2 = 1)
    (speed : ∀ z (s t : unitInterval), a*‖V (s,z)-V (t,z)‖ ≤ 2*|(s:ℝ)-t| ∧
      ∀ i, |H (s,z) i-H (t,z) i| ≤ k i*|(s:ℝ)-t|) :
    ∃ (z : Circle) (c : unitInterval), (c:ℝ) = 1/2 ∧ V (c,z) = 0 ∧
      ∀ u : unitInterval, u = 0 ∨ u = 1 →
      ∀ i, ∃ m : ℝ, |m| = k i ∧ ∀ t : unitInterval,
        |(t:ℝ)-u| ≤ b^2/2 → H (t,z) i = m*|(t:ℝ)-u| := by
  have sp : Speed V (2/a) := by
    intro z s t
    rw [div_mul_eq_mul_div,le_div_iff₀ ha,mul_comm]
    exact (speed z s t).1
  obtain ⟨_,z,c,e,_⟩ := window V (2/a) 0 start (by simp [finish]) (by norm_num) sp
  have E := edge (fun t => V (t,z)) (fun t => H (t,z)) k a b ha hb unit pool
    (fun t => energy (t,z)) (speed z)
  have mid : (c:ℝ) = 1/2 := by
    rcases le_total (c:ℝ) (1/2) with l|l
    · have q := E 0 c (by simp [start]) e
      change (|(c:ℝ)-0| ≤ 1/2) → _ at q
      have r := (q (by rw [sub_zero,abs_of_nonneg c.property.1]; exact l)).1
      simpa [abs_of_nonneg c.property.1] using r
    · have q := E 1 c (by simp [finish]) e
      change (|(c:ℝ)-1| ≤ 1/2) → _ at q
      have r := (q (by rw [abs_of_nonpos (sub_nonpos.mpr c.property.2)]; linarith)).1
      change |(c:ℝ)-1| = 1/2 at r
      rw [abs_of_nonpos (sub_nonpos.mpr c.property.2)] at r
      linarith
  refine ⟨z,c,mid,e,?_⟩
  intro u hu i
  have one : ‖V (u,z)‖ = 1 := by rcases hu with rfl|rfl <;> simp [start,finish]
  have h0 : H (u,z) = 0 := by
    have h := energy (u,z)
    rw [one] at h
    exact norm_eq_zero.mp (by nlinarith)
  obtain ⟨_,w,dist,hit⟩ := E u c one e (by rw [mid]; rcases hu with rfl|rfl <;> norm_num)
  have hi : |H (w,z) i| = k i*(b^2/2) := hit i
  have seg (t : unitInterval) (ht : |(t:ℝ)-u| ≤ b^2/2) :
      |(w:ℝ)-t| = b^2/2 - |(t:ℝ)-u| := by
    rcases hu with rfl|rfl
    · simp only [show ((0:unitInterval):ℝ) = 0 from rfl,sub_zero,abs_of_nonneg w.property.1,
        abs_of_nonneg t.property.1] at dist ht ⊢
      rw [abs_of_nonneg (by linarith : (w:ℝ)-t ≥ 0),dist]
    · change |(w:ℝ)-1| = _ at dist
      change |(t:ℝ)-1| ≤ _ at ht
      change _ = _ - |(t:ℝ)-1|
      rw [abs_of_nonpos (sub_nonpos.mpr w.property.2)] at dist
      rw [abs_of_nonpos (sub_nonpos.mpr t.property.2)] at ht ⊢
      rw [abs_of_nonpos (by linarith : (w:ℝ)-t ≤ 0)]
      linarith
  have bounds (t : unitInterval) :=
    And.intro ((speed z t u).2 i) ((speed z w t).2 i)
  have nn : 0 ≤ k i := nonneg_of_mul_nonneg_left (hi ▸ abs_nonneg (H (w,z) i) :
    0 ≤ k i*(b^2/2)) (by positivity)
  rcases le_total 0 (H (w,z) i) with pos|neg
  · refine ⟨k i,abs_of_nonneg nn,?_⟩
    rw [abs_of_nonneg pos] at hi
    intro t ht
    obtain ⟨l,r⟩ := bounds t
    rw [h0,PiLp.zero_apply,sub_zero] at l
    rw [seg t ht] at r
    linarith [(abs_le.mp l).2,(abs_le.mp r).2]
  · refine ⟨-k i,by rw [abs_neg,abs_of_nonneg nn],?_⟩
    rw [abs_of_nonpos neg] at hi
    intro t ht
    obtain ⟨l,r⟩ := bounds t
    rw [h0,PiLp.zero_apply,sub_zero] at l
    rw [seg t ht] at r
    linarith [(abs_le.mp l).1,(abs_le.mp r).1]
end
end DeepThought.PhaseLock
