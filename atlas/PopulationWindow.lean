import PopulationGain

namespace DeepThought.PopulationWindow
open Real PopulationGain
noncomputable section

def clock (e c : ℝ) := √((2+e-c)/(c+e))

private theorem rate {f : ℝ → ℝ} {x d e : ℝ} (he : 0 < e)
    (hd : HasDerivAt f d x) (lo : 0 ≤ f x) (hi : f x ≤ 2)
    (h : d^2 ≤ f x^3*(2-f x)) :
    ∃ v, HasDerivAt (fun t => clock e (f t)) v x ∧ v ≤ 1+e := by
  have a : 0 < 2+e-f x := by linarith
  have b : 0 < f x+e := by linarith
  have p := div_pos a b
  have z : 0 < clock e (f x) := sqrt_pos.mpr p
  have eq : clock e (f x)^2*(f x+e) = 2+e-f x := by
    rw [clock,sq_sqrt p.le,div_mul_cancel₀ _ b.ne']
  refine ⟨-(1+e)*d / ((f x+e)^2*clock e (f x)), ?_, ?_⟩
  · convert ((hd.const_sub (2+e)).div (hd.add_const e) b.ne').sqrt p.ne' using 1
    · rfl
    simp only [Pi.div_apply, clock]
    have zp := sqrt_pos.mpr p
    field_simp
    ring
  · have q : |d| ≤ (f x+e)^2*clock e (f x) := by
      apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
      rw [sq_abs]
      calc
        _ ≤ f x^3*(2-f x) := h
        _ ≤ (f x+e)^3*(2+e-f x) := by gcongr <;> linarith
        _ = _ := by rw [← eq]; ring
    apply (div_le_iff₀ (by positivity)).mpr
    linarith [mul_le_mul_of_nonneg_left (abs_le.mp q).1 (show 0 ≤ 1+e by positivity)]

theorem travel (f : ℝ → ℝ) (bounds : ∀ x, 0 ≤ f x ∧ f x ≤ 2)
    (speed : ∀ x, ∃ d, HasDerivAt f d x ∧ d^2 ≤ f x^3*(2-f x))
    {s t : ℝ} (hs : 0 < f s) (ht : s ≤ t) :
    2-f t ≤ (clock 0 (f s)+(t-s))^2*f t := by
  have step (e : ℝ) (he : 0 < e) :
      2+e-f t ≤ (clock e (f s)+(1+e)*(t-s))^2*(f t+e) := by
    let g := fun u => clock e (f u)
    have D (x : ℝ) : ∃ v, HasDerivAt g v x ∧ v ≤ 1+e := by
      obtain ⟨d,hd,h⟩ := speed x
      exact rate he hd (bounds x).1 (bounds x).2 h
    have bound : g t ≤ g s+(1+e)*(t-s) := by
      rcases ht.eq_or_lt with rfl|lt
      · simp
      have c : Continuous g := continuous_iff_continuousAt.mpr fun x =>
        (D x).choose_spec.1.continuousAt
      obtain ⟨x,_,dx⟩ := exists_hasDerivAt_eq_slope g (deriv g) lt c.continuousOn
        (fun x _ => (D x).choose_spec.1.differentiableAt.hasDerivAt)
      obtain ⟨v,hv,h⟩ := D x
      rw [hv.deriv] at dx
      rw [dx] at h
      linarith [(div_le_iff₀ (sub_pos.mpr lt)).mp h]
    have b : 0 < f t+e := by linarith [(bounds t).1]
    apply (div_le_iff₀ b).mp
    exact (sqrt_le_iff.mp bound).2
  have l : ContinuousAt (fun e : ℝ => 2+e-f t) 0 := by fun_prop
  have r : ContinuousAt (fun e : ℝ => (clock e (f s)+(1+e)*(t-s))^2*(f t+e)) 0 := by
    unfold clock
    fun_prop (disch := linarith)
  have h := le_of_tendsto_of_tendsto (l.continuousWithinAt (s := Set.Ioi (0:ℝ)))
    r.continuousWithinAt (Filter.eventually_of_mem self_mem_nhdsWithin step)
  simpa using h

/-- Any strict delay relative to the extremal path persists. -/
theorem no_catch_up (f : ℝ → ℝ) (bounds : ∀ x, 0 ≤ f x ∧ f x ≤ 2)
    (speed : ∀ x, ∃ d, HasDerivAt f d x ∧ d^2 ≤ f x^3*(2-f x))
    {s t : ℝ} (hs : 0 ≤ s) (ht : s ≤ t) (lag : 2/(1+s^2) < f s) :
    2/(1+t^2) < f t := by
  have p : 0 < f s := lt_trans (by positivity) lag
  have h := travel f bounds speed p ht
  have q : clock 0 (f s) < s := by
    unfold clock
    rw [add_zero,add_zero,sqrt_lt (div_nonneg (sub_nonneg.mpr (bounds s).2) p.le) hs,div_lt_iff₀ p]
    linarith [(div_lt_iff₀ (by positivity)).mp lag]
  have nn : 0 ≤ clock 0 (f s)+(t-s) :=
    add_nonneg (sqrt_nonneg _) (sub_nonneg.mpr ht)
  have pt : 0 < f t := by
    by_contra! u
    rw [le_antisymm u (bounds t).1] at h
    norm_num at h
  have sq := pow_lt_pow_left₀ (show clock 0 (f s)+(t-s) < t by linarith) nn
    (show (2:ℕ) ≠ 0 by decide)
  apply (div_lt_iff₀ (by positivity)).mpr
  linarith [mul_lt_mul_of_pos_right sq pt]

theorem population {n : ℕ} (hn : 0 < n) (s : Flow n)
    (init : P (s.v 0) = n*C (s.a 0)^2) (start : C (s.a 0) = 2)
    (t : ℝ) (ht : 0 ≤ t) : 2/(1+t^2) ≤ C (s.a t) := by
  have h := travel (fun x => C (s.a x)) (fun x => range_gain hn _) (fun x => by
    refine ⟨_, gain_rate s x, ?_⟩
    have hv : 0 ≤ variance (s.a x) := by unfold variance; positivity
    exact le_trans (le_add_of_nonneg_right (by positivity)) (critical hn s init x))
    (s := 0) (by simp [start]) ht
  simp [start,clock] at h
  apply (div_le_iff₀ (by positivity)).mpr
  linarith

end
end DeepThought.PopulationWindow
