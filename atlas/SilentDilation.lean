import Mathlib
namespace DeepThought.SilentDilation
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {a : ℝ} {N : ℕ} {v : ℕ → E}

def Trace (a : ℝ) (N : ℕ) (v : ℕ → E) : Prop :=
  ∀ i j : ℕ, i ≤ j → j ≤ N → ⟪v i, v j⟫ = a^(j-i)

def fresh (a : ℝ) (v : ℕ → E) : ℕ → E
  | 0 => v 0
  | k+1 => v (k+1) - a • v k

theorem past (h : Trace a N v) (i j : ℕ) (l : i ≤ j) (u : j+1 ≤ N) :
    ⟪v i, fresh a v (j+1)⟫ = 0 := by
  rw [fresh,inner_sub_right,real_inner_smul_right,h i (j+1) (by omega) u,h i j l (by omega),
    show j+1-i = j-i+1 by omega,pow_succ']
  ring

theorem separate (h : Trace a N v) (i j : ℕ) (l : i < j) (u : j ≤ N) :
    ⟪fresh a v i, fresh a v j⟫ = 0 := by
  cases j with
  | zero => omega
  | succ j =>
    cases i with
    | zero => exact past h 0 j (by omega) u
    | succ i =>
      change ⟪v (i+1) - a • v i, fresh a v (j+1)⟫ = 0
      rw [inner_sub_left,real_inner_smul_left,past h _ j (by omega) u,
        past h _ j (by omega) u]
      ring

theorem size (h : Trace a N v) (j : ℕ) (u : j+1 ≤ N) :
    ⟪fresh a v (j+1),fresh a v (j+1)⟫ = 1-a^2 := by
  have t := past h j j le_rfl u
  rw [fresh,inner_sub_left,real_inner_smul_left]
  rw [fresh] at t
  rw [t,inner_sub_right,real_inner_smul_right,real_inner_comm (v j) (v (j+1)),
    h j (j+1) (by omega) u,h (j+1) (j+1) le_rfl u]
  simp
  ring

theorem required [FiniteDimensional ℝ E] (h : Trace a N v) (small : a^2 < 1) :
    N+1 ≤ Module.finrank ℝ E := by
  let w := fun i : Fin (N+1) => fresh a v i.val
  have ind : LinearIndependent ℝ w := by
    apply linearIndependent_of_ne_zero_of_inner_eq_zero
    · intro i
      have hi : 0 < ⟪w i,w i⟫ := by
        unfold w
        cases e : i.val with
        | zero => rw [fresh,h 0 0 le_rfl (Nat.zero_le _)]; norm_num
        | succ k => rw [size h k (by omega)]; linarith
      intro bad
      simp [bad] at hi
    · intro i j ne
      rcases lt_or_gt_of_ne ne with l|l
      · exact separate h _ _ l (by omega)
      · rw [real_inner_comm]
        exact separate h _ _ l (by omega)
  simpa using ind.fintype_card_le_finrank

theorem orbitTrace (U : E ≃ₗᵢ[ℝ] E) (x : E)
    (h : ∀ k ≤ N, ⟪x,U^[k] x⟫ = a^k) :
    Trace a N (fun k => U^[k] x) := by
  intro i j l u
  induction i generalizing j with
  | zero => simpa using h j u
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j =>
      simp only [Function.iterate_succ_apply',U.inner_map_map,Nat.succ_sub_succ_eq_sub]
      exact ih j (by omega) (by omega)

theorem obstruction [FiniteDimensional ℝ E] (U : E ≃ₗᵢ[ℝ] E) (x : E)
    (small : a^2 < 1) : ∃ k ≤ Module.finrank ℝ E, ⟪x,U^[k] x⟫ ≠ a^k := by
  by_contra! h
  exact Nat.not_succ_le_self _ (required (orbitTrace U x h) small)

def build (a b : ℝ) (e : ℕ → E) : ℕ → E
  | 0 => e 0
  | j+1 => a • build a b e j + b • e (j+1)

variable {b : ℝ} {e : ℕ → E}

def Frame (N : ℕ) (e : ℕ → E) : Prop :=
  ∀ i j : ℕ, i ≤ N → j ≤ N → ⟪e i,e j⟫ = if i = j then 1 else 0

theorem unused (f : Frame N e) (a b : ℝ) (i j : ℕ) (l : i < j) (u : j ≤ N) :
    ⟪build a b e i,e j⟫ = 0 := by
  induction i with
  | zero => rw [build,f _ _ (by omega) u,ite_eq_right (by omega)]
  | succ i ih =>
    rw [build,inner_add_left,real_inner_smul_left,real_inner_smul_left,
      ih (by omega),f _ _ (by omega) u,ite_eq_right (by omega)]
    ring

theorem unitLength (f : Frame N e) (eq : a^2+b^2 = 1) (i : ℕ) (l : i ≤ N) :
    ⟪build a b e i,build a b e i⟫ = 1 := by
  induction i with
  | zero => rw [build,f _ _ l l,ite_eq_left rfl]
  | succ i ih =>
    have z := unused f a b i (i+1) (by omega) l
    have r : ⟪e (i+1),build a b e i⟫ = 0 := by rw [real_inner_comm,z]
    simp only [build,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
      z,r,ih (by omega),f _ _ l l,ite_true]
    nlinarith

theorem attain (f : Frame N e) (eq : a^2+b^2 = 1) :
    Trace a N (build a b e) := by
  intro i j l u
  induction j with
  | zero =>
    obtain rfl : i = 0 := by omega
    rw [unitLength f eq 0 u,pow_zero]
  | succ j ih =>
    by_cases t : i = j+1
    · subst i
      rw [unitLength f eq _ u,Nat.sub_self,pow_zero]
    rw [show build a b e (j+1) = _ from build.eq_2 a b e j,inner_add_right,
      real_inner_smul_right,real_inner_smul_right,unused f _ _ i (j+1) (by omega) u,
      ih (by omega) (by omega),show j+1-i = j-i+1 by omega,pow_succ']
    ring

theorem sharp (a : ℝ) (small : a^2 < 1) (N : ℕ) :
    ∃ w : ℕ → EuclideanSpace ℝ (Fin (N+1)), Trace a N w := by
  let B := EuclideanSpace.basisFun (Fin (N+1)) ℝ
  let t := fun i : ℕ => if h : i ≤ N then B ⟨i,by omega⟩ else 0
  have f : Frame N t := by
    intro i j l u
    simp only [t,dite_eq_left l,dite_eq_left u]
    rw [orthonormal_iff_ite.mp B.orthonormal]
    simp [Fin.ext_iff]
  exact ⟨_,attain f (b := Real.sqrt (1-a^2)) (by rw [Real.sq_sqrt (by linarith)]; ring)⟩

open Submodule
open scoped InnerProductSpace

theorem shift [FiniteDimensional ℝ E] (h : Trace a N v) (m : ℕ) (u : m ≤ N) :
    ∃ U : E ≃ₗᵢ[ℝ] E, ∀ i < m, U (v i) = v (i+1) := by
  induction m with
  | zero => exact ⟨LinearIsometryEquiv.refl ℝ E,fun i hi => by omega⟩
  | succ m ih =>
    obtain ⟨U,t⟩ := ih (by omega)
    have len (k : ℕ) (hk : k ≤ N) : ‖v k‖ = 1 := by
      have z := h k k le_rfl hk
      rw [real_inner_self_eq_norm_sq,Nat.sub_self,pow_zero] at z
      nlinarith [norm_nonneg (v k)]
    have eq : ‖U (v m)‖ = ‖v (m+1)‖ := by rw [U.norm_map,len m (by omega),len _ u]
    let R := (ℝ ∙ (U (v m) - v (m+1)))ᗮ.reflection
    refine ⟨U.trans R,?_⟩
    intro i hi
    change R (U (v i)) = _
    by_cases e : i = m
    · subst i
      exact reflection_sub eq
    have l : i < m := by omega
    rw [← t i l]
    apply reflection_mem_subspace_eq_self
    rw [mem_orthogonal_singleton_iff_inner_left]
    have z : ⟪U (v i),U (v m) - v (m+1)⟫ = 0 := by
      rw [inner_sub_right,U.inner_map_map,t i l,h i m (by omega) (by omega),
        h (i+1) (m+1) (by omega) u,Nat.succ_sub_succ_eq_sub,sub_self]
    exact z

theorem exactOrbit (a : ℝ) (small : a^2 < 1) (N : ℕ) :
    ∃ (U : EuclideanSpace ℝ (Fin (N+1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (N+1)))
      (x : EuclideanSpace ℝ (Fin (N+1))), ∀ k ≤ N, ⟪x,U^[k] x⟫ = a^k := by
  obtain ⟨w,h⟩ := sharp a small N
  obtain ⟨U,t⟩ := shift h N le_rfl
  refine ⟨U,w 0,?_⟩
  intro k hk
  have e : U^[k] (w 0) = w k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply',ih (by omega),t _ hk]
  rw [e,h 0 k (by omega) hk,Nat.sub_zero]

end
end DeepThought.SilentDilation
