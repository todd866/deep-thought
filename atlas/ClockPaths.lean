import ClockWords

namespace DeepThought.ClockPaths
open Complex Filter Topology DeepThought.SparseEar DeepThought.ClockOrbit DeepThought.ClockWords
noncomputable section

abbrev X := {q : ClockPrecision.Phases ℕ // coherent q}

def atMode (j : ℕ) (x : X) : Circle :=
  ⟨(x.val j).val,by
    change (x.val j).val ∈ Metric.sphere (0:ℂ) 1
    rw [Metric.mem_sphere,dist_zero_right,(x.val j).property]⟩

theorem sensor (j : ℕ) : Continuous (atMode j) := by
  unfold atMode
  exact (((continuous_apply j).comp continuous_subtype_val).subtype_val).subtype_mk _

theorem link (x : X) (j : ℕ) : atMode j x = atMode (j+1) x ^ 4 := by
  apply Circle.ext
  rw [Circle.coe_pow]
  exact x.property j

def relative {x y : X} (p : Path x y) (j : ℕ) : C(unitInterval,Circle) :=
  ⟨fun t => atMode j (p t) / atMode j x, ((sensor j).comp p.continuous).div_const _⟩

theorem angle {x y : X} (p : Path x y) (j : ℕ) :
    ∃ f : C(unitInterval,ℝ), f 0 = 0 ∧ ∀ t, Circle.exp (f t) = relative p j t := by
  have e : relative p j 0 = Circle.exp 0 := by simp [relative]
  have cov := Circle.isCoveringMap_exp
  exact ⟨cov.liftPath _ 0 e,cov.liftPath_zero _ 0 e,
    fun t => congrFun (cov.liftPath_lifts _ 0 e) t⟩

theorem lift {x y : X} (p : Path x y) :
    ∃ s : C(unitInterval,ℝ), s 0 = 0 ∧
      ∀ t j, ((p t).val j).val = tone (s t) j * (x.val j).val := by
  choose f hz he using angle p
  have step (j : ℕ) : (f j : unitInterval → ℝ) = fun t => 4*f (j+1) t := by
    apply Circle.isCoveringMap_exp.eq_of_comp_eq (f j).continuous
      (continuous_const.mul (f (j+1)).continuous) _ 0 (by simp [hz])
    funext t
    change Circle.exp (f j t) = Circle.exp (4*f (j+1) t)
    rw [he,show 4*f (j+1) t = (4:ℕ) • f (j+1) t by simp [nsmul_eq_mul],
      Circle.exp_nsmul,he]
    change atMode j (p t) / atMode j x = (atMode (j+1) (p t) / atMode (j+1) x)^4
    rw [link (p t) j,link x j,div_pow]
  refine ⟨⟨fun t => f 0 t / Real.pi,(f 0).continuous.div_const _⟩,by simp [hz],?_⟩
  intro t j
  have a : Real.pi*(f 0 t / Real.pi)/4^j = f j t := by
    induction j with
    | zero => rw [pow_zero,div_one,mul_div_cancel₀ _ Real.pi_ne_zero]
    | succ j ih =>
      have e := congrFun (step j) t
      rw [pow_succ,← div_div,ih]
      change f j t = 4*f (j+1) t at e
      linarith
  have h := congrArg (fun z : Circle => (z:ℂ)) (he j t)
  change (Circle.exp (f j t) : ℂ) = ((atMode j (p t) / atMode j x : Circle) : ℂ) at h
  rw [Circle.coe_exp,Circle.coe_div] at h
  have nz : (x.val j).val ≠ 0 := norm_ne_zero_iff.mp (by rw [(x.val j).property]; norm_num)
  change ((p t).val j).val = tone (f 0 t / Real.pi) j * (x.val j).val
  rw [tone,a]
  exact ((eq_div_iff nz).mp h).symm

def flow (x : X) (s : ℝ) : X :=
  ⟨fun j => ⟨tone s j * (x.val j).val,by
    rw [norm_mul,(x.val j).property,tone,norm_exp_ofReal_mul_I,mul_one]⟩,by
    intro j
    change tone s j * (x.val j).val = (tone s (j+1) * (x.val (j+1)).val)^4
    rw [chain,x.property j,mul_pow]⟩

theorem motion (x : X) : Continuous (flow x) := by
  unfold flow
  apply Continuous.subtype_mk
  apply continuous_pi
  intro j
  apply Continuous.subtype_mk
  unfold tone
  fun_prop

theorem start (x : X) : flow x 0 = x := by
  apply Subtype.ext
  funext j
  apply Subtype.ext
  simp [flow,tone]

theorem paths (x y : X) : Joined x y ↔ sameOrbit y.val x.val := by
  constructor
  · rintro ⟨p⟩
    obtain ⟨s,_,h⟩ := lift p
    exact ⟨s 1,fun j => by simpa using h 1 j⟩
  · rintro ⟨s,h⟩
    have e : flow x s = y := Subtype.ext (funext fun j => Subtype.ext (h j).symm)
    have u : Joined (flow x 0) (flow x s) :=
      (PathConnectedSpace.joined (0:ℝ) s).map (motion x)
    rwa [start,e] at u

theorem approach (x y : X) : ∃ s : ℕ → ℝ, Tendsto (fun n => flow x (s n)) atTop (𝓝 y) := by
  let s := fun n => align y.val n - align x.val n
  have l : Tendsto (fun n => flow x (s n)) atTop (𝓝 y) := by
    rw [tendsto_subtype_rng]
    apply tendsto_pi_nhds.mpr
    intro j
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop j] with n hn
    apply Subtype.ext
    change (y.val j).val = tone (s n) j * (x.val j).val
    rw [← prefixMatch x.val x.property n j hn,← addTone]
    unfold s
    rw [sub_add_cancel,prefixMatch y.val y.property n j hn]
  exact ⟨s,l⟩

theorem denseMotion (x : X) : DenseRange (flow x) := by
  intro y
  obtain ⟨s,l⟩ := approach x y
  exact mem_closure_of_tendsto l (Eventually.of_forall fun n => ⟨s n,rfl⟩)

theorem connected : IsPreconnected (Set.univ : Set X) := by
  let x : X := ⟨third,(finiteCriterion _).mp thirdExample.1⟩
  have full : closure (Set.range (flow x)) = Set.univ :=
    Set.eq_univ_of_forall (denseMotion x)
  rw [← full]
  exact (isPreconnected_range (motion x)).closure

def message (u : ℕ → Bool) : X := ⟨bank (repeatWord u),compatible _⟩

theorem separate (u v : ℕ → Bool) : Joined (message u) (message v) ↔ u = v := by
  rw [paths]
  exact (distinctOrbits v u).trans eq_comm

theorem disconnectedPaths : ¬PathConnectedSpace X := by
  intro h
  have eq := (separate (fun _ => false) (fun _ => true)).mp (h.joined _ _)
  exact Bool.false_ne_true (congrFun eq 0)

/-- Even a single point of continuity is enough to collapse an invariant. -/
theorem invariant {Y : Type} [TopologicalSpace Y] [T2Space Y] (f : X → Y)
    (h : ∀ x s, f (flow x s) = f x) (y : X) (c : ContinuousAt f y) (x : X) :
    f x = f y := by
  obtain ⟨s,l⟩ := approach x y
  have u : Tendsto (fun n => f (flow x (s n))) atTop (𝓝 (f y)) := c.tendsto.comp l
  exact tendsto_nhds_unique (tendsto_const_nhds.congr'
    (Eventually.of_forall fun n => (h x (s n)).symm)) u

theorem nowhere {Y : Type} [TopologicalSpace Y] [T2Space Y] (f : X → Y)
    (h : ∀ x s, f (flow x s) = f x) (a b : X) (ne : f a ≠ f b)
    (y : X) : ¬ ContinuousAt f y := by
  intro c
  exact ne ((invariant f h y c a).trans (invariant f h y c b).symm)

end
end DeepThought.ClockPaths
