import Mathlib
noncomputable section
namespace DeepThought.PulseRecall

-- A family of trajectories for x'' = k(t)x on the unit interval.
def x (c t : ℝ) := 1 + t^3 - t^4/2 + c*(t^3/3 - t^4/2 + t^5/5)
def v (c t : ℝ) := 3*t^2 - 2*t^3 + c*t^2*(1-t)^2
def a (c t : ℝ) := 2*t*(1-t)*(3+c*(1-2*t))
def k (c t : ℝ) := a c t / x c t

theorem trajectory (c t : ℝ) :
    HasDerivAt (x c) (v c t) t ∧ HasDerivAt (v c) (a c t) t := by
  have h := hasDerivAt_id' t
  have l := (hasDerivAt_const t (1:ℝ)).sub h
  have q := (h.pow 4).div_const 2
  have m := ((((h.pow 3).div_const 3).sub q).add ((h.pow 5).div_const 5)).const_mul c
  constructor
  · convert ((((hasDerivAt_const t (1:ℝ)).add (h.pow 3)).sub q).add m) using 1 <;>
      first | rfl | unfold v; ring
  · convert ((((h.pow 2).const_mul 3).sub ((h.pow 3).const_mul 2)).add
      (((h.pow 2).const_mul c).mul (l.pow 2))) using 1 <;> first | rfl | simp only [a, Pi.pow_apply, Pi.sub_apply]; ring

theorem physical {c t : ℝ} (hc : |c| ≤ 3) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    0 < x c t ∧ 0 ≤ k c t ∧ a c t = k c t * x c t := by
  obtain ⟨hl,hu⟩ := ht
  have hb : |1-2*t| ≤ 1 := abs_le.mpr (by constructor <;> linarith)
  have h := (abs_le.mp (show |c*(1-2*t)| ≤ 3 by
    rw [abs_mul]; nlinarith [abs_nonneg c])).1
  have ha : 0 ≤ a c t := by
    unfold a
    exact mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hu)) (by linarith)
  have hq : 0 ≤ t^3/3 - t^4/2 + t^5/5 := by
    rw [show t^3/3 - t^4/2 + t^5/5 = t^3*((t-5/4)^2/5+1/48) by ring]
    positivity
  have hx : 0 < x c t := by
    unfold x
    have hm := mul_nonneg (show 0 ≤ c+3 by linarith [(abs_le.mp hc).1]) hq
    nlinarith [mul_le_mul_of_nonneg_left hu (show 0 ≤ t^4 by positivity), pow_nonneg hl 4]
  exact ⟨hx, div_nonneg ha hx.le, (div_mul_cancel₀ _ hx.ne').symm⟩

theorem endpoints (c : ℝ) :
    x c 0 = 1 ∧ v c 0 = 0 ∧ k c 0 = 0 ∧ k c 1 = 0 ∧
    x c 1 = 3/2 + c/30 ∧ v c 1 = 1 := by
  norm_num [k,a,x,v]; ring

-- A single reversible shear after arbitrary free drift.
def kick (g : ℝ) (p : ℝ × ℝ) := (p.1,p.2+g*p.1)
def terminal (d c : ℝ) := (x c 1 + d*v c 1,v c 1)

theorem undo (g : ℝ) (p : ℝ × ℝ) : kick (-g) (kick g p) = p := by
  ext <;> simp [kick]

theorem contrast (g d c b : ℝ) :
    (kick g (terminal d c)).2 - (kick g (terminal d b)).2 = g*(c-b)/30 := by
  simp [kick,terminal,x,v]
  ring

theorem recover (g d : ℝ) (hg : g ≠ 0) :
    Function.Injective (fun c => (kick g (terminal d c)).2) := by
  intro c b he
  dsimp only at he
  have h := contrast g d c b
  rw [he,sub_self] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp (by linarith : g*(c-b) = 0)).resolve_left hg)

/-- Velocity equality is preserved by the probe precisely for zero gain. -/
theorem descends (g d : ℝ) :
    (∃ F : ℝ → ℝ, ∀ c : ℝ, |c| ≤ 3 →
      F (terminal d c).2 = (kick g (terminal d c)).2) ↔ g = 0 := by
  constructor
  · rintro ⟨F,h⟩
    by_contra hg
    have e : (0:ℝ) = 1 := by
      apply recover g d hg
      change (kick g (terminal d 0)).2 = (kick g (terminal d 1)).2
      rw [← h 0 (by norm_num), ← h 1 (by norm_num)]
      norm_num [terminal,v]
    exact zero_ne_one e
  · rintro rfl
    exact ⟨id, fun c _ => by simp [kick]⟩

end DeepThought.PulseRecall
