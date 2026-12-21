import PhaseObstruction
namespace DeepThought.PhaseProbes
open Real
noncomputable section

theorem angle (H : C(unitInterval × Circle,Circle)) (init : ∀ z, H (0,z) = H (0,1)) :
    ∃ g : C(Circle,ℝ), ∀ z, Circle.exp (g z) = H (1,z) := by
  obtain ⟨a,ha⟩ := Circle.exp_surjective (H (0,1))
  let base : C(Circle,ℝ) := ContinuousMap.const _ a
  have start : ∀ z, H (0,z) = Circle.exp (base z) := fun z => (init z).trans ha.symm
  let cov := Circle.isCoveringMap_exp
  let l := cov.liftHomotopy H base start
  exact ⟨⟨fun z => l (1,z),by fun_prop⟩,
    fun z => congrFun (cov.liftHomotopy_lifts H base start) (1,z)⟩

theorem aliasPair (H : C(unitInterval × Circle,Circle)) (init : ∀ z, H (0,z) = H (0,1)) :
    ∃ z, H (1,z) = H (1,-z) := by
  obtain ⟨g,h⟩ := angle H init
  obtain ⟨z,e⟩ := PhaseObstruction.antipode g g.continuous
  exact ⟨z,by rw [← h,← h,e]⟩

theorem worst (H : C(unitInterval × Circle,Circle)) (init : ∀ z, H (0,z) = H (0,1)) :
    ∃ z, H (1,z) = -z := by
  obtain ⟨g,h⟩ := angle H init
  obtain ⟨a,_,lo⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty g.continuous.continuousOn
  obtain ⟨b,_,hi⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty g.continuous.continuousOn
  let f (t : ℝ) := g (-Circle.exp t) - t
  have cf : Continuous f := by unfold f; fun_prop
  have l : 0 ≤ f (g a) := sub_nonneg.mpr (lo (Set.mem_univ _))
  have u : f (g b) ≤ 0 := sub_nonpos.mpr (hi (Set.mem_univ _))
  obtain ⟨t,_,e⟩ := intermediate_value_Icc' (lo (Set.mem_univ b)) cf.continuousOn
    (show (0:ℝ) ∈ Set.Icc (f (g b)) (f (g a)) from ⟨u,l⟩)
  exact ⟨-Circle.exp t,by rw [← h,sub_eq_zero.mp e,neg_neg]⟩

variable {ι : Type} [Fintype ι]

def axis (i : ι) (z : Circle) (j : ι) : Circle := by
  classical
  exact if j = i then z else 1

omit [Fintype ι] in
theorem axisCont (i : ι) : Continuous (axis i) := by
  classical
  apply continuous_pi
  intro j
  by_cases e : j = i <;> simp [axis,e,continuous_const,continuous_id']

theorem productAxis (i : ι) (z : Circle) : ∏ j, axis i z j = z := by
  classical
  simp [axis]

theorem obstruction (H : C(unitInterval × (ι → Circle),ι → Circle))
    (start : ∀ x, H (0,x) = x) (D : C(ι → Circle,Circle)) (i : ι)
    (blind : ∀ x y, (∀ j, j ≠ i → x j = y j) → D x = D y) :
    ∃ x, D (H (1,x)) = -(∏ j, x j) := by
  let K : C(unitInterval × Circle,Circle) :=
    ⟨fun p => D (H (p.1,axis i p.2)),D.continuous.comp (H.continuous.comp
      (continuous_fst.prodMk ((axisCont i).comp continuous_snd)))⟩
  have init (z) : K (0,z) = K (0,1) := by
    change D (H (0,axis i z)) = D (H (0,axis i 1))
    rw [start,start]
    exact blind _ _ (fun j ne => by simp [axis,ne])
  obtain ⟨z,e⟩ := worst K init
  exact ⟨axis i z,by rw [productAxis]; exact e⟩

theorem hiddenPair (H : C(unitInterval × (ι → Circle),ι → Circle))
    (start : ∀ x, H (0,x) = x) (F : (ι → Circle) ≃ₜ (ι → Circle))
    (finish : ∀ x, H (1,x) = F x) (i : ι) :
    ∃ x y, (∀ j, j ≠ i → F x j = F y j) ∧ (∏ j, y j) = -(∏ j, x j) := by
  classical
  let erase (x : ι → Circle) (j : ι) := if j = i then (1:Circle) else x j
  have ce : Continuous erase := by
    apply continuous_pi
    intro j
    by_cases e : j = i <;> simp [erase,e,continuous_const,continuous_apply]
  let D : C(ι → Circle,Circle) :=
    ⟨fun x => ∏ j, (F.symm (erase x)) j,by fun_prop⟩
  have blind (x y : ι → Circle) (h : ∀ j, j ≠ i → x j = y j) : D x = D y := by
    have e : erase x = erase y := by
      funext j
      by_cases t : j = i
      · simp [erase,t]
      · simp [erase,t,h j t]
    change (∏ j, F.symm (erase x) j) = ∏ j, F.symm (erase y) j
    rw [e]
  obtain ⟨x,e⟩ := obstruction H start D i blind
  rw [finish] at e
  refine ⟨x,F.symm (erase (F x)),fun j ne => ?_,e⟩
  rw [F.apply_symm_apply]; simp [erase,ne]

theorem noSingle (H : C(unitInterval × Circle,Circle)) (init : ∀ z, H (0,z) = H (0,1))
    (decode : Circle → Circle) : ¬ ∀ z, decode (H (1,z)) = z := by
  intro ok
  obtain ⟨z,e⟩ := aliasPair H init
  have h := ok z
  rw [e,ok] at h
  have g : -(z:ℂ) = (z:ℂ) := congrArg (fun w : Circle => (w:ℂ)) h
  exact (norm_ne_zero_iff.mp (by rw [Circle.norm_coe]; norm_num : ‖(z:ℂ)‖ ≠ 0))
    (by linear_combination -g / 2)

abbrev Probes := Circle × Circle

def signal (t : ℝ) (z : Circle) : Probes :=
  (Circle.exp (t*(z:ℂ).re),Circle.exp (t*(z:ℂ).im))

def read (p : Probes) : ℂ :=
  ⟨Real.arcsin (p.1:ℂ).im,Real.arcsin (p.2:ℂ).im⟩

theorem readCont : Continuous read := by
  have c : Continuous (fun p : Probes => (Real.arcsin (p.1:ℂ).im : ℂ) +
      (Real.arcsin (p.2:ℂ).im : ℂ) * Complex.I) := by fun_prop
  convert c using 1
  funext p
  apply Complex.ext <;> simp [read]

theorem channel (u : ℝ) (b : |u| ≤ 1) :
    Real.arcsin (Circle.exp u : ℂ).im = u := by
  rw [Circle.coe_exp,Complex.exp_ofReal_mul_I_im]
  exact Real.arcsin_sin (by linarith [(abs_le.mp b).1,Real.pi_gt_three])
    (by linarith [(abs_le.mp b).2,Real.pi_gt_three])

theorem recover (z : Circle) : read (signal 1 z) = (z:ℂ) := by
  have a := Complex.abs_re_le_norm (z:ℂ)
  have b := Complex.abs_im_le_norm (z:ℂ)
  rw [Circle.norm_coe] at a b
  apply Complex.ext
  · simpa only [read,signal,one_mul] using channel _ a
  · simpa only [read,signal,one_mul] using channel _ b

variable {X : Type} [TopologicalSpace X]

def move (P : C(X,Circle)) (t : ℝ) (p : X × Probes) : X × Probes :=
  (p.1,p.2 * signal t (P p.1))

def undo (P : C(X,Circle)) (t : ℝ) (p : X × Probes) : X × Probes :=
  (p.1,p.2 / signal t (P p.1))

theorem motion (P : C(X,Circle)) :
    Continuous (fun p : ℝ × X × Probes => move P p.1 p.2) ∧
    Continuous (fun p : ℝ × X × Probes => undo P p.1 p.2) ∧
    (∀ p, move P 0 p = p) ∧
    (∀ t, Function.LeftInverse (undo P t) (move P t)) ∧
    (∀ t, Function.RightInverse (undo P t) (move P t)) ∧
    ∀ x, read (move P 1 (x,1)).2 = (P x:ℂ) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · unfold move signal; fun_prop
  · unfold undo signal; fun_prop
  · intro p; simp [move,signal,Prod.mk_one_one]
  · intro t p; simp [move,undo]
  · intro t p; simp [move,undo]
  · intro x; simp [move,recover]

end
end DeepThought.PhaseProbes
