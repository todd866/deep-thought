import TwoCosine
noncomputable section
namespace DeepThought.PolyPhase
open PhaseRank PhaseFeedback Real Polynomial
variable {k n : ℕ}

abbrev Dir (k : ℕ) := {x : Fin (k+1) → ℝ // x ≠ 0}
def flip (x : Dir k) : Dir k := ⟨-x.val,neg_ne_zero.mpr x.property⟩
def BU (k : ℕ) := ∀ f : Dir k → Fin k → ℝ, Continuous f → ∃ x, f x = f (flip x)

def sample (x : Dir k) (i : Fin n) : ℝ := ∑ j : Fin (k+1), x.val j * (i.val:ℝ)^j.val

abbrev Large (n k : ℕ) := {s : Finset (Fin n) // k < s.card}
theorem nonempty (h : k < n) : (Finset.univ : Finset (Large n k)).Nonempty :=
  ⟨⟨Finset.univ,by simpa using h⟩,Finset.mem_univ _⟩
theorem members (s : Large n k) : s.val.Nonempty :=
  Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) s.property)

def peak (s : Large n k) (x : Dir k) := s.val.sup' (members s) fun i => |sample x i|
def scale (h : k < n) (x : Dir k) := Finset.univ.inf' (nonempty h) fun s => peak s x

theorem positive (h : k < n) (x : Dir k) : 0 < scale h x := by
  apply (Finset.lt_inf'_iff _).mpr
  intro s _
  by_contra! small
  let p : ℝ[X] := ∑ j : Fin (k+1), C (x.val j) * X^j.val
  have deg : p.natDegree ≤ k := by
    apply natDegree_sum_le_of_forall_le
    intro j _
    exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]; omega)
  have inj : Function.Injective (fun i : s.val => (i.val.val:ℝ)) := by
    intro a b e
    apply Subtype.ext
    apply Fin.ext
    change (a.val.val:ℝ) = b.val.val at e
    exact_mod_cast e
  have zero (i : s.val) : p.eval (i.val.val:ℝ) = 0 := by
    have l : |sample x i.val| ≤ peak s x :=
      Finset.le_sup' (fun j => |sample x j|) i.property
    have a := abs_nonpos_iff.mp (l.trans small)
    simpa [p,eval_finsetSum,sample] using a
  have z : p = 0 := p.eq_zero_of_natDegree_lt_card_of_eval_eq_zero inj zero
    (by rw [Fintype.card_coe]; exact deg.trans_lt s.property)
  apply x.property
  funext j
  have e := congrArg (fun q : ℝ[X] => q.coeff j.val) z
  simpa [p,finsetSum_coeff,coeff_C_mul_X_pow,Fin.val_inj] using e

theorem sampleContinuous (i : Fin n) : Continuous (fun x : Dir k => sample x i) := by
  unfold sample
  apply continuous_finsetSum
  intro j _
  exact ((continuous_apply j).comp continuous_subtype_val).mul continuous_const

theorem scaleContinuous (h : k < n) : Continuous (scale h) := by
  have c (s : Large n k) : Continuous (peak s) := by
    have q := Continuous.finset_sup' (f := fun i (x : Dir k) => |sample x i|) (members s)
      (by intro i _; exact (sampleContinuous i).abs)
    convert q using 1
    funext x
    simp [peak,Finset.sup'_apply]
  have q := Continuous.finset_inf' (f := fun s (x : Dir k) => peak s x) (nonempty h)
    (fun s _ => c s)
  convert q using 1
  funext x
  simp [scale,Finset.inf'_apply]

def angle (h : k < n) (x : Dir k) (i : Fin n) :=
  TwoCosine.clip (sample x i / scale h x) * (π/2)
def phases (h : k < n) (x : Dir k) : Torus n := fun i => Circle.exp (angle h x i)

theorem reverseAngle (h : k < n) (x : Dir k) (i : Fin n) :
    angle h (flip x) i = -angle h x i := by
  have a (j : Fin n) : sample (flip x) j = -sample x j := by
    simp [sample,flip,Finset.sum_neg_distrib]
  have e : scale h (flip x) = scale h x := by
    simp only [scale,peak,a,abs_neg]
  have c (t : ℝ) : TwoCosine.clip (-t) = -TwoCosine.clip t := by
    simp only [TwoCosine.clip,min_def,max_def]
    split_ifs <;> linarith
  unfold angle
  rw [a,e,neg_div,c,neg_mul]

theorem hidden (h : k < n) (bu : BU k) (F : Torus n → Fin k → ℝ) (hf : Continuous F) :
    ∃ u v : Torus n, first n (coords u) = first n (coords v) ∧ F u = F v ∧
      ∃ s : Finset (Fin n), n ≤ s.card+k ∧ ∀ i ∈ s, u i = -v i := by
  have cp : Continuous (phases h) := by
    apply continuous_pi
    intro i
    have q := (sampleContinuous (k:=k) i).div (scaleContinuous h) (fun x => (positive h x).ne')
    unfold phases angle TwoCosine.clip
    have ce : Continuous Circle.exp := by fun_prop
    exact ce.comp ((continuous_const.min (continuous_const.max q)).mul continuous_const)
  obtain ⟨x,hx⟩ := bu (F ∘ phases h) (hf.comp cp)
  refine ⟨phases h x, phases h (flip x),?_,hx,?_⟩
  · funext i
    change (Circle.exp (angle h x i) : ℂ).re = (Circle.exp (angle h (flip x) i) : ℂ).re
    have a (t : ℝ) : (Circle.exp t : ℂ).re = Real.cos t := by simp [Circle.coe_exp,Complex.exp_re]
    rw [reverseAngle,a,a,Real.cos_neg]
  let bad := Finset.univ.filter fun i : Fin n => |sample x i| < scale h x
  have b : bad.card ≤ k := by
    by_contra! big
    let s : Large n k := ⟨bad,big⟩
    have l : scale h x ≤ peak s x := Finset.inf'_le (fun t => peak t x) (Finset.mem_univ s)
    apply (not_lt_of_ge l)
    exact (Finset.sup'_lt_iff _).mpr fun i hi => (Finset.mem_filter.mp hi).2
  refine ⟨badᶜ,by rw [Finset.card_compl,Fintype.card_fin]; omega,?_⟩
  intro i hi
  have r : scale h x ≤ |sample x i| := le_of_not_gt fun t =>
    (Finset.mem_compl.mp hi) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,t⟩)
  have p := positive h x
  have l : 1 ≤ |sample x i / scale h x| := by
    rw [abs_div,abs_of_pos p,le_div_iff₀ p,one_mul]
    exact r
  have e : angle h x i = π/2 ∨ angle h x i = -(π/2) := by
    unfold angle TwoCosine.clip
    rcases le_abs.mp l with t|t
    · left; rw [min_eq_left (le_max_of_le_right t),one_mul]
    · right; rw [max_eq_left (by linarith : sample x i / scale h x ≤ -1),
        min_eq_right (by norm_num),neg_one_mul]
  apply Circle.ext
  rcases e with e|e <;>
    simp [phases,reverseAngle,e,Circle.coe_neg,Circle.coe_exp,Complex.exp_mul_I]

theorem sharp (h : k ≤ n) :
    ∃ F : Torus n → Fin k → ℝ, Continuous F ∧ ∀ u v : Torus n,
      first n (coords u) = first n (coords v) → F u = F v →
      ∀ s : Finset (Fin n), (∀ i ∈ s, u i = -v i) → s.card ≤ n-k := by
  let j : Fin k → Fin n := Fin.castLE h
  refine ⟨fun u t => (u (j t) : ℂ).im,by fun_prop,fun u v a b s o => ?_⟩
  have sub : Finset.univ.image j ⊆ sᶜ := by
    intro i hi
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hi
    have e : u (j t) = v (j t) := Circle.ext (Complex.ext (congrFun a (j t)) (congrFun b t))
    apply Finset.mem_compl.mpr
    intro mem
    have r := o (j t) mem
    rw [e] at r
    have q := congrArg (fun z : Circle => (z : ℂ)) r
    simp only [Circle.coe_neg] at q
    exact Circle.coe_ne_zero _ (by linear_combination (norm := ring) q / 2)
  have inj : Function.Injective j := fun _ _ e => Fin.ext (congrArg (fun i : Fin n => i.val) e)
  have bound := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Finset.card_compl,
    Fintype.card_fin,Fintype.card_fin] at bound
  have l := Finset.card_le_univ s
  rw [Fintype.card_fin] at l
  omega

end DeepThought.PolyPhase
