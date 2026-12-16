import CommitCircle

/-! Reading a single circular register twice can overcome its
single-snapshot obstruction. With unrestricted initial memory one
further reading is necessary and sufficient in this class of writes. -/
namespace DeepThought.CommitHistory
noncomputable section

abbrev Pair := Circle × Circle
abbrev Writer := ℝ → (Pair ≃ₜ Pair)

/-- Start a write from a known common register setting. -/
theorem one (F : Writer) (hc : Continuous (fun a : ℝ × Pair => F a.1 a.2))
    (init : ∀ p, F 0 p = p) (t : ℝ) (m : Circle) :
    ∃ z : Circle, (F t (z,m)).2 = (F t (-z,m)).2 := by
  let H : C(unitInterval × Circle, Circle) :=
    ⟨fun a => (F (a.1.val * t) (a.2,m)).2,
      (hc.comp (show Continuous (fun a : unitInterval × Circle =>
        (a.1.val * t, a.2, m)) by fun_prop)).snd⟩
  have h : ∀ z, H (0,z) = m := by simp [H, init]
  simpa [H] using CommitCircle.antipodes H h

/-- Fix any first reading m. Even if the next time is chosen on that
basis, opposite signals can have both readings in common. The initial
register contents are unrestricted and may differ. -/
theorem two (F : Writer) (hc : Continuous (fun a : ℝ × Pair => F a.1 a.2))
    (keep : ∀ t p, (F t p).1 = p.1) (s t : ℝ) (m : Circle) :
    ∃ z b c : Circle, (F s (z,b)).2 = m ∧ (F s (-z,c)).2 = m ∧
      (F t (z,b)).2 = (F t (-z,c)).2 := by
  let a (z : Circle) := (F s).symm (z,m)
  have ha : Continuous a := (F s).symm.continuous.comp (continuous_id.prodMk continuous_const)
  have e (z : Circle) : F s (a z) = (z,m) := (F s).apply_symm_apply _
  have signal (z : Circle) : z = (a z).1 := by simpa only [e] using keep s (a z)
  let H : C(unitInterval × Circle, Circle) :=
    ⟨fun x => (F (s+x.1.val*(t-s)) (a x.2)).2,
      (hc.comp (show Continuous (fun x : unitInterval × Circle =>
        (s+x.1.val*(t-s),a x.2)) by fun_prop)).snd⟩
  have h : ∀ z, H (0,z) = m := by simp [H, e]
  obtain ⟨z,hz⟩ := CommitCircle.antipodes H h
  have final : (F t (a z)).2 = (F t (a (-z))).2 := by simpa [H] using hz
  have pair (u : Circle) : (u,(a u).2) = a u := Prod.ext (signal u) rfl
  refine ⟨z,(a z).2,(a (-z)).2,?_⟩
  rw [pair, pair, e, e]
  exact ⟨rfl,rfl,final⟩

/-- The coefficients interpolate (0,0), (1,0), (0,1) at times 0,1,2. -/
def rotate (t : ℝ) (z : Circle) : Circle :=
  Circle.exp (t*(2-t)*(z : ℂ).re + t*(t-1)/2*(z : ℂ).im)

theorem moving : Continuous (fun a : ℝ × Circle => rotate a.1 a.2) := by
  unfold rotate
  exact Circle.exp.continuous.comp (by fun_prop)

def schedule : Writer := fun t =>
  { toFun := fun p => (p.1,rotate t p.1 * p.2)
    invFun := fun p => (p.1,(rotate t p.1)⁻¹ * p.2)
    left_inv := by intro p; simp
    right_inv := by intro p; simp
    continuous_toFun := continuous_fst.prodMk
      ((moving.comp (continuous_const.prodMk continuous_fst)).mul continuous_snd)
    continuous_invFun := continuous_fst.prodMk
      ((moving.comp (continuous_const.prodMk continuous_fst)).inv.mul continuous_snd) }

theorem continuous_schedule : Continuous (fun a : ℝ × Pair => schedule a.1 a.2) :=
  continuous_snd.fst.prodMk ((moving.comp
    (continuous_fst.prodMk continuous_snd.fst)).mul continuous_snd.snd)

theorem zero (p : Pair) : schedule 0 p = p := by simp [schedule,rotate]

theorem keep (t : ℝ) (p : Pair) : (schedule t p).1 = p.1 := rfl

def read (m a b : Circle) : ℂ :=
  ⟨Complex.arg ((a / m : Circle) : ℂ), Complex.arg ((b / m : Circle) : ℂ)⟩

theorem exact (z m : Circle) :
    read m (schedule 1 (z,m)).2 (schedule 2 (z,m)).2 = (z : ℂ) := by
  have x : |(z : ℂ).re| ≤ 1 := (Complex.abs_re_le_norm _).trans (Circle.norm_coe z).le
  have y : |(z : ℂ).im| ≤ 1 := (Complex.abs_im_le_norm _).trans (Circle.norm_coe z).le
  have arg (u : ℝ) (h : |u| ≤ 1) : Complex.arg (Circle.exp u : ℂ) = u :=
    Circle.arg_exp (by linarith [(abs_le.mp h).1, Real.two_le_pi])
      (by linarith [(abs_le.mp h).2, Real.two_le_pi])
  apply Complex.ext <;> norm_num [read, schedule, rotate]
  · simpa only [Circle.coe_exp] using arg _ x
  · simpa only [Circle.coe_exp] using arg _ y

theorem three (z m : Circle) :
    read (schedule 0 (z,m)).2 (schedule 1 (z,m)).2 (schedule 2 (z,m)).2 = (z : ℂ) := by
  rw [zero]
  exact exact z m

end
end DeepThought.CommitHistory
