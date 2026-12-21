import SilentRewind
namespace DeepThought.SilentCotangent
open DeepThought.SilentMachine DeepThought.SilentAutonomy DeepThought.SilentRewind
open scoped ContDiff
noncomputable section
abbrev Phase (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := E × (E →L[ℝ] ℝ)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def liftMap (f g : E → E) (z : Phase E) : Phase E :=
  (f z.1,z.2.comp (fderiv ℝ g (f z.1)))

def form (u v : Phase E) : ℝ := v.2 u.1 - u.2 v.1

theorem smoothLift {f g : E → E} (a : ContDiff ℝ ∞ f) (b : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (liftMap f g) := by
  have d : ContDiff ℝ ∞ (fderiv ℝ g) := b.fderiv_right (by simp)
  unfold liftMap
  fun_prop

theorem cancelD {f g : E → E} (a : ContDiff ℝ ∞ f) (b : ContDiff ℝ ∞ g)
    (l : Function.LeftInverse g f) (x v : E) :
    fderiv ℝ g (f x) (fderiv ℝ f x v) = v := by
  have e := fderiv_comp x (b.differentiable (by simp) (f x)) (a.differentiable (by simp) x)
  rw [show g ∘ f = id from funext l,fderiv_id] at e
  exact (congrArg (fun d : E →L[ℝ] E => d v) e).symm

theorem undoLift {f g : E → E} (a : ContDiff ℝ ∞ f) (b : ContDiff ℝ ∞ g)
    (l : Function.LeftInverse g f) : Function.LeftInverse (liftMap g f) (liftMap f g) := by
  intro z
  apply Prod.ext
  · exact l _
  · apply ContinuousLinearMap.ext
    intro v
    simp only [liftMap,ContinuousLinearMap.comp_apply,l z.1,cancelD a b l]

theorem tautological {f g : E → E} (a : ContDiff ℝ ∞ f) (b : ContDiff ℝ ∞ g)
    (l : Function.LeftInverse g f) (z v : Phase E) :
    (liftMap f g z).2 ((fderiv ℝ (liftMap f g) z v).1) = z.2 v.1 := by
  have h := (smoothLift a b).differentiable (by simp) z
  have d := fderiv.fst h
  change fderiv ℝ (f ∘ Prod.fst) z = _ at d
  rw [fderiv_comp z (a.differentiable (by simp) z.1) differentiableAt_fst,fderiv_fst] at d
  have e : (fderiv ℝ (liftMap f g) z v).1 = fderiv ℝ f z.1 v.1 :=
    congrArg (fun t : Phase E →L[ℝ] E => t v) d.symm
  rw [e]
  exact congrArg z.2 (cancelD a b l z.1 v.1)

theorem differentiatePair {H : Phase E → Phase E} (s : ContDiff ℝ ∞ H)
    (t : ∀ z v, (H z).2 ((fderiv ℝ H z v).1) = z.2 v.1) (z u v : Phase E) :
    (H z).2 ((fderiv ℝ (fderiv ℝ H) z u v).1) +
      (fderiv ℝ H z u).2 ((fderiv ℝ H z v).1) = u.2 v.1 := by
  have h := (s.differentiable (by simp) z).hasFDerivAt
  have d : ContDiff ℝ ∞ (fderiv ℝ H) := s.fderiv_right (by simp)
  have k := (d.differentiable (by simp) z).hasFDerivAt
  have e := h.snd.clm_apply (k.clm_apply (hasFDerivAt_const v z)).fst
  have r := (hasFDerivAt_snd (𝕜 := ℝ) (p := z)).clm_apply (hasFDerivAt_const v.1 z)
  have eq : (fun x => (H x).2 ((fderiv ℝ H x v).1)) = (fun x : Phase E => x.2 v.1) :=
    funext (fun x => t x v)
  rw [eq] at e
  have j := congrArg (fun m : Phase E →L[ℝ] ℝ => m u) (e.unique r)
  simpa using j

theorem symplectic {f g : E → E} (a : ContDiff ℝ ∞ f) (b : ContDiff ℝ ∞ g)
    (l : Function.LeftInverse g f) (z u v : Phase E) :
    form (fderiv ℝ (liftMap f g) z u) (fderiv ℝ (liftMap f g) z v) = form u v := by
  have s := smoothLift a b
  have d := differentiatePair s (tautological a b l) z
  have h := d u v
  have k := d v u
  have e : IsSymmSndFDerivAt ℝ (liftMap f g) z :=
    s.contDiffAt.isSymmSndFDerivAt (by simp)
  rw [e u v] at h
  unfold form
  linarith

variable {n : ℕ}
def machine (P : Program (Fin n)) := liftMap (advance P) (rewind P)
def axis : World := (0,0,1)

theorem canonical (P : Program (Fin n)) :
    ContDiff ℝ ∞ (machine P) ∧
    Function.LeftInverse (liftMap (rewind P) (advance P)) (machine P) ∧
    Function.RightInverse (liftMap (rewind P) (advance P)) (machine P) ∧
    ∀ z u v, form (fderiv ℝ (machine P) z u) (fderiv ℝ (machine P) z v) = form u v := by
  obtain ⟨a,b⟩ := smoothBoth P
  obtain ⟨l,r⟩ := DeepThought.SilentRewind.inverse P
  exact ⟨smoothLift a b,undoLift a b l,undoLift b a r,symplectic a b l⟩

theorem contraction (P : Program (Fin n)) (c : Config (Fin n)) (h : ℝ)
    (z : h ∈ Set.Ioo 0 (base n / 4)) :
    fderiv ℝ (advance P) (startWorld c h) axis = (base n)⁻¹ • axis := by
  have line : HasDerivAt (startWorld c) axis h := by
    exact (hasDerivAt_const h (embed c)).prodMk ((hasDerivAt_const h (0 : Space)).prodMk (hasDerivAt_id' h))
  have a := ((smoothBoth P).1.differentiable (by simp) (startWorld c h)).hasFDerivAt.comp_hasDerivAt h line
  have b : HasDerivAt (fun t => startWorld (step P c) (save (key c) t)) ((base n)⁻¹ • axis) h := by
    have d := ((hasDerivAt_id' h).div_const (base n)).const_add (label (key c))
    simpa [axis,save,startWorld,one_div] using
      (hasDerivAt_const h (embed (step P c))).prodMk ((hasDerivAt_const h (0 : Space)).prodMk d)
  apply a.unique
  apply b.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds z] with t ht
  exact update P c t (Set.Ioo_subset_Icc_self ht)

theorem expansion (P : Program (Fin n)) (c : Config (Fin n)) (h : ℝ)
    (z : h ∈ Set.Ioo 0 (base n / 4)) (p : World →L[ℝ] ℝ) :
    (machine P (startWorld c h,p)).2 axis = base n * p axis := by
  have a := cancelD (smoothBoth P).1 (smoothBoth P).2
    (DeepThought.SilentRewind.inverse P).1 (startWorld c h) axis
  rw [contraction P c h z,map_smul] at a
  have e := congrArg p a
  rw [map_smul,smul_eq_mul] at e
  change p (fderiv ℝ (rewind P) (advance P (startWorld c h)) axis) = _
  rw [← e,mul_inv_cancel_left₀ (basePos n).ne']

theorem projected (P : Program (Fin n)) (z : Phase World) (k : ℕ) :
    ((machine P)^[k] z).1 = (advance P)^[k] z.1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact congrArg (advance P) ih

theorem fullInterval (P : Program (Fin n)) (c : Config (Fin n)) (h : ℝ)
    (z : h ∈ Set.Icc 0 (base n / 4)) (p : World →L[ℝ] ℝ) :
    (machine P (startWorld c h,p)).2 axis = base n * p axis := by
  have s := (canonical P).1.continuous
  have e : IsClosed {t : ℝ | (machine P (startWorld c t,p)).2 axis = base n * p axis} := by
    apply isClosed_eq _ continuous_const
    unfold startWorld
    fun_prop
  have d : closure (Set.Ioo 0 (base n / 4)) ⊆
      {t : ℝ | (machine P (startWorld c t,p)).2 axis = base n * p axis} :=
    closure_minimal (fun t ht => expansion P c t ht p) e
  rw [closure_Ioo (show (0:ℝ) ≠ base n / 4 by linarith [basePos n])] at d
  exact d z

theorem momentumRun (P : Program (Fin n)) (c : Config (Fin n)) (p : World →L[ℝ] ℝ) (k : ℕ) :
    ((machine P)^[k] (startWorld c 0,p)).2 axis = (base n)^k * p axis := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨h,z,e⟩ := follows P c k
    have d := projected P (startWorld c 0,p) k
    simp only [e] at d
    rw [Function.iterate_succ_apply',pow_succ',mul_assoc,← ih]
    generalize (machine P)^[k] (startWorld c 0,p) = w at d ⊢
    rcases w with ⟨x,y⟩
    change x = _ at d
    subst x
    exact fullInterval P _ h z y

end
end DeepThought.SilentCotangent
