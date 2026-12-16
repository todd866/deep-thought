import PhaseClass

/-! A single continuous path visits every input circle in turn.
The k-th turn takes time 1 / ((k+1)(k+2)). This parameterisation has
no uniform speed bound on the individual oscillators. -/
namespace DeepThought.PhaseScan
open PhaseLift PhaseClass Real Set Filter Topology
noncomputable section

def tick (n : ℕ) : ℝ := 1 - 1 / ((n:ℝ)+1)

theorem increasing : StrictMono tick := by
  intro i j h
  have e : (i:ℝ) < j := by exact_mod_cast h
  exact sub_lt_sub_left (one_div_lt_one_div_of_lt (by positivity)
    (add_lt_add_left e 1)) 1

theorem starts (i : ℕ) : 0 ≤ tick i := by
  simpa [tick] using (increasing.monotone (Nat.zero_le i))

theorem before_end (i : ℕ) : tick i < 1 := sub_lt_self _ (by positivity)

theorem limit : Tendsto tick atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun i => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  unfold tick
  simpa [one_div] using (tendsto_const_nhds (x := (1:ℝ))).sub h.inv_tendsto_atTop

def fraction (i : ℕ) (t : ℝ) :=
  min 1 (max 0 ((t-tick i)/(tick (i+1)-tick i)))

def scan : C(ℝ, Torus) :=
  ⟨fun t i => Circle.exp (2*π*fraction i t),by
    apply continuous_pi
    intro i
    unfold fraction
    fun_prop⟩

theorem quiet {i : ℕ} {t : ℝ} (h : t ≤ tick i ∨ tick (i+1) ≤ t) : scan t i = 1 := by
  have d := sub_pos.mpr (increasing (Nat.lt_succ_self i))
  change Circle.exp (2*π*fraction i t) = 1
  unfold fraction
  rcases h with lo|hi
  · rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr lo) d.le),
      min_eq_right zero_le_one,mul_zero,Circle.exp_zero]
  · have enough : 1 ≤ (t-tick i)/(tick (i+1)-tick i) := by
      rw [le_div_iff₀ d]
      linarith
    rw [min_eq_left (enough.trans (le_max_right _ _)),mul_one]
    exact Circle.exp_eq_one.mpr ⟨1,by simp⟩

theorem single {i : ℕ} {t : ℝ} (inside : t ∈ Icc (tick i) (tick (i+1)))
    {j : ℕ} (ne : j ≠ i) : scan t j = 1 := by
  apply quiet
  rcases ne.lt_or_gt with a|a
  · exact Or.inr ((increasing.monotone a).trans inside.1)
  · exact Or.inl (inside.2.trans (increasing.monotone a))

theorem visit (i : ℕ) (z : Circle) :
    ∃ t ∈ Icc (0:ℝ) 1, scan t = fun j => if j = i then z else 1 := by
  let a := Circle.angleDiff 1 z
  have lo : 0 ≤ a := Circle.angleDiff_nonneg _ _
  have hi : a < 2*π := Circle.angleDiff_lt_two_pi _ _
  let s := a/(2*π)
  have hs : s ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg lo (by positivity),(div_lt_one (by positivity)).mpr hi |>.le⟩
  have d := sub_pos.mpr (increasing (Nat.lt_succ_self i))
  let t := tick i + s*(tick (i+1)-tick i)
  have good : t ∈ Icc (tick i) (tick (i+1)) := by
    constructor <;> unfold t <;> nlinarith [hs.1, hs.2]
  refine ⟨t,⟨(starts i).trans good.1,good.2.trans (before_end _).le⟩,?_⟩
  funext j
  by_cases eq : j = i
  · subst j
    have rate : fraction i t = s := by
      unfold fraction t
      rw [add_sub_cancel_left,mul_div_cancel_right₀ _ d.ne',max_eq_right hs.1,min_eq_right hs.2]
    change Circle.exp (2*π*fraction i t) = _
    rw [rate,show 2*π*s = a from mul_div_cancel₀ _ (by positivity)]
    simpa [a] using (Circle.exp_angleDiff_mul (x := 1) (y := z))
  · simp [single good eq,eq]

theorem reconstruct {f g : Sensor}
    (h : ∀ t ∈ Icc (0:ℝ) 1, f (scan t) = g (scan t)) : f.Homotopic g := by
  refine (one_at_a_time _ _).mpr (fun i => ?_)
  have e : probe f i = probe g i := by
    apply ContinuousMap.ext
    intro z
    obtain ⟨t,ht,hit⟩ := visit i z
    have same := h t ht
    rw [hit] at same
    exact same
  rw [e]

end
end DeepThought.PhaseScan
