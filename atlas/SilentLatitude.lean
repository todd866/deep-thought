import SilentOrientation
namespace DeepThought.SilentLatitude
open DeepThought.SilentDilation DeepThought.SilentOrientation Submodule
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {a : ℝ} {N : ℕ}

theorem bounds (U : E ≃ₗᵢ[ℝ] E) (x : E) (pos : 1 ≤ N)
    (h : ∀ k ≤ N, ⟪x,U^[k] x⟫ = a^k) :
    |⟪x,U^[N+1] x⟫ - a^(N+1)| ≤ 1-a^2 := by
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
  have q : ⟪s,r⟫ = g := by
    unfold s
    rw [inner_sub_left,real_inner_smul_left,r0,sr 1 le_rfl pos]
    ring

  have sl : ⟪s,s⟫ = d := by
    change ⟪y 0 - a • y 1,s⟫ = _
    rw [inner_sub_left,real_inner_smul_left,s0,ss 1 le_rfl pos]
    ring
  have j : ⟪r,s⟫ = g := by rw [real_inner_comm,q]
  have l := real_inner_self_nonneg (x := s+r)
  have u := real_inner_self_nonneg (x := s-r)
  simp only [inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,sl,rr,j,q] at l u
  change |g| ≤ d
  rw [abs_le]
  constructor <;> linarith

variable [FiniteDimensional ℝ E]

theorem steer (U : E ≃ₗᵢ[ℝ] E) (x : E) (pos : 1 ≤ N) (small : a^2 < 1)
    (h : ∀ k ≤ N+1, ⟪x,U^[k] x⟫ = a^k) (c : ℝ) (hc : c^2 ≤ 1) :
    ∃ V : E ≃ₗᵢ[ℝ] E, 0 < sign V ∧ (∀ k ≤ N, V^[k] x = U^[k] x) ∧
      ⟪x,V^[N+1] x⟫ = a^(N+1) + c*(1-a^2) := by
  let y := fun k : ℕ => U^[k] x
  have t : Trace a (N+1) y := orbitTrace U x h
  let s := y 0 - a • y 1
  let r := fresh a y (N+1)
  let d := 1-a^2
  have ss (i : ℕ) (l : 1 ≤ i) (u : i ≤ N+1) : ⟪y i,s⟫ = 0 := by
    unfold s
    rw [real_inner_comm,inner_sub_left,real_inner_smul_left,t 0 i (by omega) u,
      t 1 i l u,Nat.sub_zero,← pow_succ',Nat.sub_add_cancel l,sub_self]
  have s0 : ⟪y 0,s⟫ = d := by
    unfold s d
    rw [inner_sub_right,real_inner_smul_right,t 0 0 le_rfl (by omega),t 0 1 (by omega) (by omega)]
    norm_num
    ring
  have sl : ⟪s,s⟫ = d := by
    change ⟪y 0 - a • y 1,s⟫ = _
    rw [inner_sub_left,real_inner_smul_left,s0,ss 1 le_rfl (by omega)]
    ring
  have rl : ⟪r,r⟫ = d := size t N le_rfl
  have rs : ⟪s,r⟫ = 0 := by
    change ⟪y 0 - a • y 1,fresh a y (N+1)⟫ = _
    rw [inner_sub_left,real_inner_smul_left,past t 0 N (by omega) le_rfl,past t 1 N pos le_rfl]
    ring
  let b := Real.sqrt (1-c^2)
  have bs : b^2 = 1-c^2 := Real.sq_sqrt (by linarith)
  let z := c • s + b • r
  have normeq : ‖r‖ = ‖z‖ := by
    have j : ⟪r,s⟫ = 0 := by rw [real_inner_comm,rs]
    have zl : ⟪z,z⟫ = d := by
      unfold z
      simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,rs,j,sl,rl]
      linear_combination d * bs
    rw [real_inner_self_eq_norm_sq] at zl rl
    nlinarith [norm_nonneg r,norm_nonneg z]
  let R := (ℝ ∙ (r-z))ᗮ.reflection
  let S := (ℝ ∙ s)ᗮ.reflection
  have nz : s ≠ 0 := by
    intro e
    rw [e,inner_zero_left] at sl
    unfold d at sl
    linarith
  have ds : sign S = -1 := by
    change LinearMap.det (ℝ ∙ s)ᗮ.reflection.toLinearMap = _
    rw [det_reflection,orthogonal_orthogonal,finrank_span_singleton nz,pow_one]
  have sf (i : ℕ) (l : 1 ≤ i) (u : i ≤ N+1) : S (y i) = y i := by
    apply reflection_mem_subspace_eq_self
    rw [mem_orthogonal_singleton_iff_inner_left,ss i l u]
  have rf (i : ℕ) (l : 1 ≤ i) (u : i ≤ N) : R (y i) = y i := by
    apply reflection_mem_subspace_eq_self
    rw [mem_orthogonal_singleton_iff_inner_left,inner_sub_right]
    have o : ⟪y i,r⟫ = 0 := past t i N u le_rfl
    unfold z
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,o,ss i l (by omega)]
    ring
  obtain ⟨V,orient,act⟩ : ∃ V : E ≃ₗᵢ[ℝ] E, 0 < sign V ∧ ∀ i ≤ N, V (y i) = R (y (i+1)) := by
    have yz (i : ℕ) : U (y i) = y (i+1) := (Function.iterate_succ_apply' U i x).symm
    rcases lt_or_gt_of_ne (nonzero (U.trans R)) with m|m
    · refine ⟨(U.trans S).trans R,?_,?_⟩
      · rw [product,product,ds]
        rw [product] at m
        linarith
      · intro i u
        change R (S (U (y i))) = _
        rw [yz,sf _ (by omega) (by omega)]
    · exact ⟨U.trans R,m,fun i _ => congrArg R (yz i)⟩
  have same (k : ℕ) (u : k ≤ N) : V^[k] x = y k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply',ih (by omega),act k (by omega),rf _ (by omega) u]
  refine ⟨V,orient,same,?_⟩
  have L : R r = z := reflection_sub normeq
  have o : ⟪y 0,r⟫ = 0 := past t 0 N (by omega) le_rfl
  have e : y (N+1) = r + a • y N := by unfold r; rw [fresh,sub_add_cancel]
  rw [Function.iterate_succ_apply',same N le_rfl,act N le_rfl,e,map_add,L,map_smul,rf N pos le_rfl]
  change ⟪y 0,c • s + b • r + a • y N⟫ = _
  rw [inner_add_right,inner_add_right,real_inner_smul_right,real_inner_smul_right,
    real_inner_smul_right,s0,o,t 0 N (by omega) (by omega),Nat.sub_zero,pow_succ']
  unfold d
  ring

theorem extendHistory {v : ℕ → E} (h : Trace a N v) (small : a^2 < 1)
    (room : N+2 ≤ Module.finrank ℝ E) :
    ∃ U : E ≃ₗᵢ[ℝ] E, (∀ k ≤ N, U^[k] (v 0) = v k) ∧
      ∀ k ≤ N+1, ⟪v 0,U^[k] (v 0)⟫ = a^k := by
  let B := stdOrthonormalBasis ℝ E
  let t := fun i : ℕ => if l : i ≤ N+1 then B ⟨i,by omega⟩ else 0
  have f : Frame (N+1) t := by
    intro i j l u
    simp only [t,dite_eq_left l,dite_eq_left u]
    rw [orthonormal_iff_ite.mp B.orthonormal]
    simp [Fin.ext_iff]
  let w := build a (Real.sqrt (1-a^2)) t
  have g : Trace a (N+1) w := attain f (by rw [Real.sq_sqrt (by linarith)]; ring)
  have g' : Trace a N w := fun i j l u => g i j l (by omega)
  obtain ⟨C,e⟩ := align g' h (N+1) le_rfl
  have trace : Trace a (N+1) (fun i => C (w i)) := by
    intro i j l u
    rw [C.inner_map_map,g i j l u]
  obtain ⟨U,act⟩ := shift trace (N+1) le_rfl
  have eq (k : ℕ) (l : k ≤ N+1) : U^[k] (v 0) = C (w k) := by
    induction k with
    | zero => exact (e 0 (by omega)).symm
    | succ k ih =>
      rw [Function.iterate_succ_apply',ih (by omega)]
      exact act k l
  refine ⟨U,fun k l => (eq k (by omega)).trans (e k (by omega)),?_⟩
  intro k l
  rw [eq k l,← e 0 (by omega),C.inner_map_map,g 0 k (by omega) l,Nat.sub_zero]

theorem interval {v : ℕ → E} (h : Trace a N v) (small : a^2 < 1)
    (pos : 1 ≤ N) (room : N+2 ≤ Module.finrank ℝ E) (z : ℝ) :
    (∃ V : E ≃ₗᵢ[ℝ] E, 0 < sign V ∧ (∀ k ≤ N, V^[k] (v 0) = v k) ∧
      ⟪v 0,V^[N+1] (v 0)⟫ = z) ↔ |z - a^(N+1)| ≤ 1-a^2 := by
  constructor
  · rintro ⟨V,_,t,rfl⟩
    apply bounds V _ pos
    intro k l
    rw [t k l,h 0 k (by omega) l,Nat.sub_zero]
  intro l
  obtain ⟨U,t,g⟩ := extendHistory h small room
  let c := (z-a^(N+1))/(1-a^2)
  have d : 0 < 1-a^2 := by linarith
  have hc : c^2 ≤ 1 := by
    have j : |c| ≤ 1 := by
      unfold c
      rw [abs_div,abs_of_pos d,div_le_iff₀ d,one_mul]
      exact l
    nlinarith [sq_abs c, abs_nonneg c]
  obtain ⟨V,s,e,r⟩ := steer U _ pos small g c hc
  refine ⟨V,s,fun k u => (e k u).trans (t k u),?_⟩
  rw [r]
  unfold c
  rw [div_mul_cancel₀ _ d.ne']
  ring

end
end DeepThought.SilentLatitude
