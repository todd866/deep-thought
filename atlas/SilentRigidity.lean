import SilentCotangent
namespace DeepThought.SilentRigidity
open DeepThought.SilentMachine DeepThought.SilentAutonomy DeepThought.SilentRewind
open DeepThought.SilentCotangent
open scoped ContDiff
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Covers (H : Phase E → Phase E) (f : E → E) : Prop where
  diff : Differentiable ℝ H
  baseDiff : Differentiable ℝ f
  projects : ∀ z, (H z).1 = f z.1
  preserves : ∀ z u v, form (fderiv ℝ H z u) (fderiv ℝ H z v) = form u v

variable {H : Phase E → Phase E} {f : E → E}

theorem firstD (a : Covers H f) (z v : Phase E) :
    (fderiv ℝ H z v).1 = fderiv ℝ f z.1 v.1 := by
  have d := fderiv.fst (a.diff z)
  rw [show (fun x => (H x).1) = f ∘ Prod.fst from funext a.projects,
    fderiv_comp z (a.baseDiff z.1) differentiableAt_fst,fderiv_fst] at d
  exact congrArg (fun t : Phase E →L[ℝ] E => t v) d.symm

theorem vertical (a : Covers H f) (z : Phase E) (u : E) (p : E →L[ℝ] ℝ) :
    (fderiv ℝ H z (0,p)).2 (fderiv ℝ f z.1 u) = p u := by
  have h := a.preserves z (u,0) (0,p)
  simpa only [form,firstD a,map_zero,sub_zero] using h

theorem finiteGap (a : Covers H f) (x u : E) (p q : E →L[ℝ] ℝ) :
    (H (x,p)).2 (fderiv ℝ f x u) - (H (x,q)).2 (fderiv ℝ f x u) = p u - q u := by
  let r := fun t : E →L[ℝ] ℝ => (H (x,t)).2 (fderiv ℝ f x u) - t u
  have zero (t : E →L[ℝ] ℝ) : HasFDerivAt r (0 : (E →L[ℝ] ℝ) →L[ℝ] ℝ) t := by
    have l := (hasFDerivAt_const (𝕜 := ℝ) x t).prodMk (hasFDerivAt_id (𝕜 := ℝ) t)
    have h := ((a.diff (x,t)).hasFDerivAt.comp t l).snd
    have j := (h.clm_apply (hasFDerivAt_const (fderiv ℝ f x u) t)).sub
      ((hasFDerivAt_id (𝕜 := ℝ) t).clm_apply (hasFDerivAt_const u t))
    convert j using 1
    · rfl
    · ext v
      simp
      exact (sub_eq_zero.mpr (vertical a (x,t) u v)).symm
  have e := is_const_of_fderiv_eq_zero (fun t => (zero t).differentiableAt)
    (fun t => (zero t).fderiv) p q
  unfold r at e
  linarith

theorem affineFreedom (a : Covers H f) {g : E → E} (b : ContDiff ℝ ∞ f) (d : ContDiff ℝ ∞ g)
    (l : Function.LeftInverse g f) (r : Function.RightInverse g f) (x : E) (p : E →L[ℝ] ℝ) :
    (H (x,p)).2 = (liftMap f g (x,p)).2 + (H (x,0)).2 := by
  apply ContinuousLinearMap.ext
  intro v
  have e := finiteGap a x (fderiv ℝ g (f x) v) p 0
  have k := cancelD d b r (f x) v
  rw [l x] at k
  simp only [k, zero_apply, sub_zero] at e
  exact sub_eq_iff_eq_add.mp e

variable {n : ℕ} {P : Program (Fin n)} {G : Phase World → Phase World}

theorem archiveGap (a : Covers G (advance P)) (c : Config (Fin n)) (h : ℝ)
    (z : h ∈ Set.Icc 0 (base n / 4)) (p q : World →L[ℝ] ℝ) :
    (G (startWorld c h,p)).2 axis - (G (startWorld c h,q)).2 axis =
       base n * (p axis - q axis) := by
  have s := a.diff.continuous
  have e : IsClosed {t : ℝ | (G (startWorld c t,p)).2 axis - (G (startWorld c t,q)).2 axis =
      base n * (p axis - q axis)} := by
    apply isClosed_eq _ continuous_const
    unfold startWorld
    fun_prop
  refine (closure_minimal (s := Set.Ioo 0 (base n / 4)) ?_ e) ?_
  · intro t ht
    have d := finiteGap a (startWorld c t) axis p q
    rw [contraction P c t ht,map_smul,map_smul,smul_eq_mul,smul_eq_mul,← mul_sub] at d
    exact (mul_inv_cancel_left₀ (basePos n).ne' _).symm.trans (congrArg (fun x => base n * x) d)
  · rw [closure_Ioo (show (0:ℝ) ≠ base n / 4 by linarith [basePos n])]
    exact z

theorem gapRun (a : Covers G (advance P)) (c : Config (Fin n)) (p q : World →L[ℝ] ℝ) (k : ℕ) :
    (G^[k] (startWorld c 0,p)).2 axis - (G^[k] (startWorld c 0,q)).2 axis =
      (base n)^k * (p axis - q axis) := by
  have proj (t : World →L[ℝ] ℝ) (m : ℕ) :
      (G^[m] (startWorld c 0,t)).1 = (advance P)^[m] (startWorld c 0) := by
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',a.projects,ih]
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨h,z,e⟩ := follows P c k
    have l := (proj p k).trans e
    have r := (proj q k).trans e
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',pow_succ',mul_assoc,← ih]
    generalize G^[k] (startWorld c 0,p) = v at l ⊢
    generalize G^[k] (startWorld c 0,q) = w at r ⊢
    rcases v with ⟨x,y⟩
    rcases w with ⟨x',y'⟩
    simp only at l r
    subst x x'
    exact archiveGap a _ h z y y'

theorem boundedUnique (a : Covers G (advance P)) (c : Config (Fin n)) (p q : World →L[ℝ] ℝ)
    (M : ℝ) (hp : ∀ k : ℕ, |(G^[k] (startWorld c 0,p)).2 axis| ≤ M)
    (hq : ∀ k : ℕ, |(G^[k] (startWorld c 0,q)).2 axis| ≤ M) :
    p axis = q axis := by
  by_contra ne
  have d := abs_pos.mpr (sub_ne_zero.mpr ne)
  have b : 1 < base n := by
    unfold base
    linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card (Key n))]
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt ((M+M)/|p axis-q axis|) b
  have t := abs_sub _ _ |>.trans (add_le_add (hp k) (hq k))
  rw [gapRun a c p q k,abs_mul,abs_of_pos (pow_pos (basePos n) k)] at t
  exact (not_lt.mpr t) ((div_lt_iff₀ d).mp hk)

end
end DeepThought.SilentRigidity
