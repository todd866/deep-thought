import SilentDilation
namespace DeepThought.SilentEcho
open DeepThought.SilentDilation
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {a : ℝ} {N : ℕ} {v : ℕ → E}

theorem saturated [FiniteDimensional ℝ E] (h : Trace a N v) (small : a^2 < 1)
    (dim : Module.finrank ℝ E = N+1) (w : E) (zero : ∀ i ≤ N, ⟪v i,w⟫ = 0) : w = 0 := by
  let K := LinearMap.ker (innerSL ℝ w).toLinearMap
  have mem (i : ℕ) (t : i ≤ N) : v i ∈ K := by
    change ⟪w,v i⟫ = 0
    rw [real_inner_comm,zero i t]
  let u : ℕ → K := fun i => ⟨v (min i N),mem _ (min_le_right _ _)⟩
  have e : Trace a N u := by
    intro i j l t
    change ⟪v (min i N),v (min j N)⟫ = _
    rw [min_eq_left (by omega : i ≤ N),min_eq_left t,h i j l t]
  have top : K = ⊤ := Submodule.eq_top_of_finrank_eq
    ((Submodule.finrank_le K).antisymm (dim.symm ▸ required e small))
  have m : w ∈ K := top.symm ▸ Submodule.mem_top
  change ⟪w,w⟫ = 0 at m
  exact inner_self_eq_zero.mp m

theorem echo [FiniteDimensional ℝ E] (U : E ≃ₗᵢ[ℝ] E) (x : E)
    (small : a^2 < 1) (pos : 1 ≤ N) (dim : Module.finrank ℝ E = N+1)
    (h : ∀ k ≤ N, ⟪x,U^[k] x⟫ = a^k) :
    |⟪x,U^[N+1] x⟫ - a^(N+1)| = 1-a^2 := by
  let y := fun k : ℕ => U^[k] x
  have t : Trace a N y := orbitTrace U x h
  let r := y (N+1) - a • y N
  let s := y 0 - a • y 1
  let g := ⟪x,U^[N+1] x⟫ - a^(N+1)
  let d := 1-a^2
  have yz (i : ℕ) : U (y i) = y (i+1) := (Function.iterate_succ_apply' U i x).symm
  have rr : ⟪r,r⟫ = d := by
    have z : U (fresh a y N) = r := by
      obtain ⟨j,e⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
      unfold r
      rw [e,fresh,map_sub,map_smul,yz,yz]
    rw [← z,U.inner_map_map]
    obtain ⟨j,e⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
    rw [e,size t j (by omega)]
  have sr (i : ℕ) (l : 1 ≤ i) (u : i ≤ N) : ⟪y i,r⟫ = 0 := by
    obtain ⟨j,e⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    obtain ⟨k,f⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
    unfold r
    rw [e,f,← yz j,← yz (k+1),← yz k,← map_smul,← map_sub,U.inner_map_map,yz k]
    exact past t j k (by omega) (by omega)
  have ss (i : ℕ) (l : 1 ≤ i) (u : i ≤ N) : ⟪y i,s⟫ = 0 := by
    unfold s
    rw [real_inner_comm,inner_sub_left,real_inner_smul_left,t 0 i (by omega) u,
      t 1 i l u,Nat.sub_zero,← pow_succ',Nat.sub_add_cancel l,sub_self]
  have r0 : ⟪y 0,r⟫ = g := by
    unfold r
    rw [inner_sub_right,real_inner_smul_right,t 0 N (by omega) le_rfl,Nat.sub_zero]
    unfold g
    rw [pow_succ']
    rfl
  have s0 : ⟪y 0,s⟫ = d := by
    unfold s d
    rw [inner_sub_right,real_inner_smul_right,t 0 0 le_rfl (by omega),t 0 1 (by omega) pos]
    norm_num
    ring
  have w : d • r - g • s = 0 := by
    apply saturated t small dim
    intro i u
    rw [inner_sub_right,real_inner_smul_right,real_inner_smul_right]
    by_cases z : i = 0
    · rw [z,r0,s0]; ring
    rw [sr i (by omega) u,ss i (by omega) u]
    ring
  have q : ⟪s,r⟫ = g := by
    unfold s
    rw [inner_sub_left,real_inner_smul_left,r0,sr 1 le_rfl pos]
    ring
  have eq := congrArg (fun b => ⟪b,r⟫) w
  simp only [inner_sub_left,real_inner_smul_left,rr,q,inner_zero_left] at eq
  change |g| = d
  have hd : 0 < d := by unfold d; linarith
  nlinarith [sq_abs g,abs_nonneg g]

open Submodule
open scoped InnerProductSpace

theorem flipEcho [FiniteDimensional ℝ E] (U : E ≃ₗᵢ[ℝ] E) (x : E)
    (pos : 1 ≤ N) (h : ∀ k ≤ N, ⟪x,U^[k] x⟫ = a^k) :
    ∃ V : E ≃ₗᵢ[ℝ] E, (∀ k ≤ N, V^[k] x = U^[k] x) ∧
      V^[N+1] x + U^[N+1] x = (2*a) • U^[N] x := by
  let r := U^[N+1] x - a • U^[N] x
  let R := (ℝ ∙ r)ᗮ.reflection
  have fixed (j : ℕ) (l : j < N) : R (U^[j+1] x) = U^[j+1] x := by
    apply reflection_mem_subspace_eq_self
    rw [mem_orthogonal_singleton_iff_inner_left]
    obtain ⟨k,f⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
    unfold r
    rw [f,Function.iterate_succ_apply' U j,Function.iterate_succ_apply' U (k+1),
      Function.iterate_succ_apply' U k,← map_smul,← map_sub,U.inner_map_map]
    rw [← Function.iterate_succ_apply' U k]
    exact past (orbitTrace U x h) j k (by omega) (by omega)
  have neg : R r = -r := by
    apply reflection_mem_subspace_orthogonalComplement_eq_neg
    rw [Submodule.orthogonal_orthogonal]
    exact mem_span_singleton_self _
  let V := U.trans R
  have same (k : ℕ) (l : k ≤ N) : V^[k] x = U^[k] x := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply',ih (by omega)]
      change R (U (U^[k] x)) = _
      rw [← Function.iterate_succ_apply' U k]
      exact fixed k l
  refine ⟨V,same,?_⟩
  have rn : R (U^[N] x) = U^[N] x := by
    obtain ⟨k,f⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
    rw [f]
    exact fixed k (by omega)
  unfold r at neg
  rw [map_sub,map_smul,rn] at neg
  rw [Function.iterate_succ_apply' V N,same N le_rfl]
  change R (U (U^[N] x)) + _ = _
  rw [← Function.iterate_succ_apply' U N,sub_eq_iff_eq_add.mp neg]
  module

theorem alternatives [FiniteDimensional ℝ E] (U : E ≃ₗᵢ[ℝ] E) (x : E)
    (small : a^2 < 1) (pos : 1 ≤ N) (dim : Module.finrank ℝ E = N+1)
    (h : ∀ k ≤ N, ⟪x,U^[k] x⟫ = a^k) :
    ∃ V : E ≃ₗᵢ[ℝ] E, (∀ k ≤ N, V^[k] x = U^[k] x) ∧
      |⟪x,U^[N+1] x⟫ - ⟪x,V^[N+1] x⟫| = 2*(1-a^2) := by
  obtain ⟨V,t,e⟩ := flipEcho U x pos h
  refine ⟨V,t,?_⟩
  have eq := congrArg (fun z => ⟪x,z⟫) e
  simp only [inner_add_right,real_inner_smul_right,h N le_rfl] at eq
  have m : ⟪x,U^[N+1] x⟫ - ⟪x,V^[N+1] x⟫ =
      2*(⟪x,U^[N+1] x⟫ - a^(N+1)) := by rw [pow_succ']; linarith
  rw [m,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),echo U x small pos dim h]

theorem forecast [FiniteDimensional ℝ E] (U : E ≃ₗᵢ[ℝ] E) (x : E)
    (small : a^2 < 1) (pos : 1 ≤ N) (dim : Module.finrank ℝ E = N+1)
    (h : ∀ k ≤ N, ⟪x,U^[k] x⟫ = a^k) (predict : (Fin (N+1) → E) → ℝ) :
    ∃ V : E ≃ₗᵢ[ℝ] E, (∀ k ≤ N, V^[k] x = U^[k] x) ∧
      1-a^2 ≤ |predict (fun i => V^[i.val] x) - ⟪x,V^[N+1] x⟫| := by
  obtain ⟨V,t,e⟩ := alternatives U x small pos dim h
  let z := predict (fun i => U^[i.val] x)
  by_cases b : 1-a^2 ≤ |z - ⟪x,U^[N+1] x⟫|
  · exact ⟨U,fun _ _ => rfl,b⟩
  refine ⟨V,t,?_⟩
  rw [show (fun i : Fin (N+1) => V^[i.val] x) = (fun i => U^[i.val] x)
    from funext fun i => t _ (by omega)]
  have j := abs_sub_le ⟪x,U^[N+1] x⟫ z ⟪x,V^[N+1] x⟫
  rw [e,abs_sub_comm _ z] at j
  change 1-a^2 ≤ |z - ⟪x,V^[N+1] x⟫|
  linarith

end
end DeepThought.SilentEcho
