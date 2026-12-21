import SilentEcho
namespace DeepThought.SilentOrientation
open DeepThought.SilentDilation Submodule
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {a : ℝ} {N : ℕ} {v w : ℕ → E}

def sign (U : E ≃ₗᵢ[ℝ] E) := LinearMap.det U.toLinearEquiv.toLinearMap

theorem product (U V : E ≃ₗᵢ[ℝ] E) : sign (U.trans V) = sign V * sign U :=
  LinearMap.det_comp V.toLinearEquiv.toLinearMap U.toLinearEquiv.toLinearMap

theorem nonzero (U : E ≃ₗᵢ[ℝ] E) : sign U ≠ 0 := by
  have h := product U U.symm
  rw [show U.trans U.symm = LinearIsometryEquiv.refl ℝ E by ext; simp] at h
  intro bad
  rw [bad,mul_zero] at h
  exact one_ne_zero ((show sign (LinearIsometryEquiv.refl ℝ E) = 1 from LinearMap.det_id).symm.trans h)

theorem determine [FiniteDimensional ℝ E] (h : Trace a N v) (small : a^2 < 1)
    (dim : Module.finrank ℝ E = N+1) (A B : E ≃ₗᵢ[ℝ] E)
    (eq : ∀ i ≤ N, A (v i) = B (v i)) : A = B := by
  let K := LinearMap.ker (A.toLinearEquiv.toLinearMap - B.toLinearEquiv.toLinearMap)
  have mem (i : ℕ) (t : i ≤ N) : v i ∈ K := sub_eq_zero.mpr (eq i t)
  let u : ℕ → K := fun i => ⟨v (min i N),mem _ (min_le_right _ _)⟩
  have e : Trace a N u := by
    intro i j l t
    change ⟪v (min i N),v (min j N)⟫ = _
    rw [min_eq_left (by omega : i ≤ N),min_eq_left t,h i j l t]
  have top : K = ⊤ := Submodule.eq_top_of_finrank_eq
    ((Submodule.finrank_le K).antisymm (dim.symm ▸ required e small))
  ext x
  have m : x ∈ K := top.symm ▸ Submodule.mem_top
  exact sub_eq_zero.mp (show A x - B x = 0 from m)

theorem opposite [FiniteDimensional ℝ E] (h : Trace a N v) (small : a^2 < 1)
    (dim : Module.finrank ℝ E = N+1) (A B : E ≃ₗᵢ[ℝ] E)
    (eq : ∀ i < N, A (v i) = B (v i)) (ne : A ≠ B) : sign B = -sign A := by
  let r := A (v N) - B (v N)
  have nz : r ≠ 0 := by
    intro z
    apply ne
    apply determine h small dim A B
    intro i t
    rcases lt_or_eq_of_le t with l|l
    · exact eq i l
    · subst i; exact sub_eq_zero.mp z
  let R := (ℝ ∙ r)ᗮ.reflection
  have b : A.trans R = B := by
    apply determine h small dim
    intro i t
    change R (A (v i)) = B (v i)
    rcases lt_or_eq_of_le t with l|l
    · rw [← eq i l]
      apply reflection_mem_subspace_eq_self
      rw [mem_orthogonal_singleton_iff_inner_left]
      unfold r
      rw [inner_sub_right,A.inner_map_map,eq i l,B.inner_map_map,sub_self]
    · subst i
      exact reflection_sub (by rw [A.norm_map,B.norm_map])
  have d : sign R = -1 := by
    change LinearMap.det (ℝ ∙ r)ᗮ.reflection.toLinearMap = _
    rw [det_reflection,orthogonal_orthogonal,finrank_span_singleton nz,pow_one]
  rw [← b,product,d,neg_one_mul]

theorem rigid [FiniteDimensional ℝ E] (h : Trace a N v) (small : a^2 < 1)
    (dim : Module.finrank ℝ E = N+1) (A B : E ≃ₗᵢ[ℝ] E)
    (eq : ∀ i < N, A (v i) = B (v i)) (orient : sign A = sign B) : A = B := by
  by_contra ne
  have e := opposite h small dim A B eq ne
  exact nonzero A (by linarith)

theorem align (h : Trace a N v) (g : Trace a N w) (m : ℕ) (u : m ≤ N+1) :
    ∃ C : E ≃ₗᵢ[ℝ] E, ∀ i < m, C (v i) = w i := by
  induction m with
  | zero => exact ⟨LinearIsometryEquiv.refl ℝ E,fun i hi => by omega⟩
  | succ m ih =>
    obtain ⟨C,t⟩ := ih (by omega)
    have eq : ‖C (v m)‖ = ‖w m‖ := by
      rw [C.norm_map]
      have d := (h m m le_rfl (by omega)).trans (g m m le_rfl (by omega)).symm
      rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at d
      nlinarith [norm_nonneg (v m),norm_nonneg (w m)]
    let R := (ℝ ∙ (C (v m) - w m))ᗮ.reflection
    refine ⟨C.trans R,?_⟩
    intro i hi
    change R (C (v i)) = _
    by_cases e : i = m
    · subst i; exact reflection_sub eq
    have l : i < m := by omega
    rw [← t i l]
    apply reflection_mem_subspace_eq_self
    rw [mem_orthogonal_singleton_iff_inner_left,inner_sub_right,C.inner_map_map,t i l,
      h i m (by omega) (by omega),g i m (by omega) (by omega),sub_self]

theorem conjugate [FiniteDimensional ℝ E] (U V : E ≃ₗᵢ[ℝ] E) (x y : E)
    (small : a^2 < 1) (dim : Module.finrank ℝ E = N+1)
    (h : ∀ k ≤ N, ⟪x,U^[k] x⟫ = a^k) (g : ∀ k ≤ N, ⟪y,V^[k] y⟫ = a^k)
    (bit : 0 < sign U ↔ 0 < sign V) :
    ∃ C : E ≃ₗᵢ[ℝ] E, C x = y ∧ ∀ z, C (U z) = V (C z) := by
  have t := orbitTrace U x h
  obtain ⟨C,e⟩ := align t (orbitTrace V y g) (N+1) le_rfl
  have j (i : ℕ) (l : i < N) : (U.trans C) (U^[i] x) = (C.trans V) (U^[i] x) := by
    change C (U (U^[i] x)) = V (C (U^[i] x))
    rw [← Function.iterate_succ_apply' U i,e (i+1) (by omega),e i (by omega),
      Function.iterate_succ_apply' V i]
  have same : U.trans C = C.trans V := by
    by_contra ne
    have d := opposite t small dim _ _ j ne
    rw [product,product,mul_comm (sign V),← mul_neg] at d
    have neg := mul_left_cancel₀ (nonzero C) d
    rw [neg] at bit
    rcases lt_or_gt_of_ne (nonzero U) with l|l
    · exact (not_lt.mpr l.le) (bit.mpr (by linarith))
    · linarith [bit.mp l]
  exact ⟨C,e 0 (by omega),fun z => DFunLike.congr_fun same z⟩

theorem allReadings [FiniteDimensional ℝ E] (U V : E ≃ₗᵢ[ℝ] E) (x y : E)
    (small : a^2 < 1) (dim : Module.finrank ℝ E = N+1)
    (h : ∀ k ≤ N, ⟪x,U^[k] x⟫ = a^k) (g : ∀ k ≤ N, ⟪y,V^[k] y⟫ = a^k)
    (bit : 0 < sign U ↔ 0 < sign V) (k : ℕ) : ⟪x,U^[k] x⟫ = ⟪y,V^[k] y⟫ := by
  obtain ⟨C,c,j⟩ := conjugate U V x y small dim h g bit
  have e : C (U^[k] x) = V^[k] y := by
    induction k with
    | zero => exact c
    | succ k ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',j,ih]
  rw [← C.inner_map_map x (U^[k] x),c,e]

def HasHalfStep (U : E ≃ₗᵢ[ℝ] E) := ∃ W : E ≃ₗᵢ[ℝ] E, W.trans W = U

theorem halfPositive {U : E ≃ₗᵢ[ℝ] E} (half : HasHalfStep U) : 0 < sign U := by
  obtain ⟨W,rfl⟩ := half
  rw [product,← pow_two]
  exact sq_pos_of_ne_zero (nonzero W)

theorem sampled [FiniteDimensional ℝ E] (U V : E ≃ₗᵢ[ℝ] E) (x y : E)
    (small : a^2 < 1) (dim : Module.finrank ℝ E = N+1)
    (h : ∀ k ≤ N, ⟪x,U^[k] x⟫ = a^k) (g : ∀ k ≤ N, ⟪y,V^[k] y⟫ = a^k)
    (p : HasHalfStep U) (q : HasHalfStep V) (k : ℕ) :
    ⟪x,U^[k] x⟫ = ⟪y,V^[k] y⟫ :=
  allReadings U V x y small dim h g (iff_of_true (halfPositive p) (halfPositive q)) k

theorem otherOrientation [FiniteDimensional ℝ E] (U : E ≃ₗᵢ[ℝ] E) (x : E)
    (small : a^2 < 1) (pos : 1 ≤ N) (dim : Module.finrank ℝ E = N+1)
    (h : ∀ k ≤ N, ⟪x,U^[k] x⟫ = a^k) :
    ∃ V : E ≃ₗᵢ[ℝ] E, (∀ k ≤ N, V^[k] x = U^[k] x) ∧
      |⟪x,U^[N+1] x⟫ - ⟪x,V^[N+1] x⟫| = 2*(1-a^2) ∧
      ¬ (0 < sign U ↔ 0 < sign V) := by
  obtain ⟨V,t,e⟩ := SilentEcho.alternatives U x small pos dim h
  refine ⟨V,t,e,?_⟩
  intro bit
  have g (k : ℕ) (l : k ≤ N) : ⟪x,V^[k] x⟫ = a^k := by rw [t k l,h k l]
  rw [allReadings U V x x small dim h g bit (N+1),sub_self,abs_zero] at e
  linarith

end
end DeepThought.SilentOrientation
