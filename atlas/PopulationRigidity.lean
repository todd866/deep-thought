import PopulationWindow

namespace DeepThought.PopulationRigidity
open Real PopulationGain PopulationWindow
noncomputable section
variable {n : ℕ} {T : ℝ}

private theorem same {f g : ℝ → ℝ} {a b x : ℝ} (ht : 0 < T)
    (eq : Set.EqOn f g (Set.Icc 0 T)) (hx : x ∈ Set.Icc 0 T)
    (df : HasDerivAt f a x) (dg : HasDerivAt g b x) : a = b := by
  have u := uniqueDiffOn_Icc ht x hx
  have q : HasDerivWithinAt f b (Set.Icc 0 T) x :=
    dg.hasDerivWithinAt.congr (fun _ h => eq h) (eq hx)
  exact (df.hasDerivWithinAt.derivWithin u).symm.trans (q.derivWithin u)

private theorem refRate (x : ℝ) :
    HasDerivAt (fun t : ℝ => 2/(1+t^2)) (-4*x/(1+x^2)^2) x := by
  convert (hasDerivAt_const x (2:ℝ)).div (((hasDerivAt_id' x).pow 2).const_add 1)
    (show 1+x^2 ≠ 0 by positivity) using 1
  norm_num
  ring

/-- One extremal reading fixes every block's entire cosine history. -/
theorem history (hn : 0 < n) (s : Flow n)
    (init : P (s.v 0) = n*C (s.a 0)^2) (start : C (s.a 0) = 2)
    (ht : 0 < T) (hit : C (s.a T) = 2/(1+T^2)) (i : Fin n) :
    Set.EqOn (fun x => cos (s.a x i)) (fun x => 2/(1+x^2)-1) (Set.Icc 0 T) := by
  have path : Set.EqOn (fun x => C (s.a x)) (fun x => 2/(1+x^2)) (Set.Icc 0 T) := by
    intro x hx
    apply le_antisymm _ (population hn s init start x hx.1)
    by_contra! lag
    have h := no_catch_up (fun u => C (s.a u)) (fun u => range_gain hn _) (fun u => by
      refine ⟨_, gain_rate s u, ?_⟩
      have hv : 0 ≤ variance (s.a u) := by unfold variance; positivity
      exact le_trans (le_add_of_nonneg_right (by positivity)) (critical hn s init u))
      hx.1 hx.2 lag
    exact (ne_of_lt h) hit.symm
  intro x hx
  have p : C (s.a x) = 2/(1+x^2) := path hx
  have d := same ht path hx (gain_rate s x) (refRate x)
  have sat : (J (s.a x) (s.v x)/n)^2 = C (s.a x)^3*(2-C (s.a x)) := by
    rw [d,p]
    field_simp
    ring
  have h := critical hn s init x
  have z : variance (s.a x) ≤ 0 := by
    by_contra! pos
    have c : 0 < C (s.a x) := p.symm ▸ (by positivity : 0 < 2/(1+x^2))
    have v : 0 < variance (s.a x)/n*C (s.a x)^2 := by positivity
    linarith
  have le : (cos (s.a x i)-(C (s.a x)-1))^2 ≤ variance (s.a x) :=
    Finset.single_le_sum (f := fun j => (cos (s.a x j)-(C (s.a x)-1))^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  change cos (s.a x i) = 2/(1+x^2)-1
  rw [← p]
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (le.trans z) (sq_nonneg _)))

theorem launch (hn : 0 < n) (s : Flow n)
    (init : P (s.v 0) = n*C (s.a 0)^2) (start : C (s.a 0) = 2)
    (ht : 0 < T) (hit : C (s.a T) = 2/(1+T^2)) (i : Fin n) :
    s.v 0 i ^ 2 = 4 := by
  have h := history hn s init start ht hit i
  have d : Set.EqOn (fun x => -sin (s.a x i)*s.v x i)
      (fun x => -4*x/(1+x^2)^2) (Set.Icc 0 T) := by
    intro x hx
    exact same ht h hx (s.da x i).cos ((refRate x).sub_const 1)
  have r : HasDerivAt (fun x : ℝ => -4*x/(1+x^2)^2) (-4) 0 := by
    convert ((hasDerivAt_id' (0:ℝ)).const_mul (-4)).div
      ((((hasDerivAt_id' (0:ℝ)).pow 2).const_add 1).pow 2) (by norm_num) using 1; norm_num
  have e := same ht d (Set.left_mem_Icc.mpr ht.le)
    (((s.da 0 i).sin.neg).mul (s.dv 0 i)) r
  have a : cos (s.a 0 i) = 1 := by
    have q := h (Set.left_mem_Icc.mpr ht.le)
    norm_num at q
    exact q
  have b : sin (s.a 0 i) = 0 := by nlinarith [sin_sq_add_cos_sq (s.a 0 i)]
  rw [a,b] at e
  nlinarith

theorem strict_delay (hn : 0 < n) (s : Flow n)
    (init : P (s.v 0) = n*C (s.a 0)^2) (start : C (s.a 0) = 2)
    (mixed : ∃ i j, s.v 0 i ^ 2 ≠ s.v 0 j ^ 2) (ht : 0 < T) :
    2/(1+T^2) < C (s.a T) := by
  obtain ⟨i,j,h⟩ := mixed
  refine (population hn s init start T ht.le).lt_of_ne fun eq => h ?_
  have q := launch hn s init start ht eq.symm
  exact (q i).trans (q j).symm

end
end DeepThought.PopulationRigidity
