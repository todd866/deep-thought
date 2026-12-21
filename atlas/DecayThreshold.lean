import RobustDecay
namespace DeepThought.DecayThreshold
open DeepThought.SilentDilation DeepThought.ScalarReturn DeepThought.RobustDecay
open scoped RealInnerProductSpace
noncomputable section
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable {a ε : ℝ} {N : ℕ} {v : ℕ → E} {w : ℕ → F}

def cost (a : ℝ) (N : ℕ) := 1 + N * ((1+a)/(1-a))
def gain (a : ℝ) (i : ℕ) : ℝ := if i = 0 then 1 else 1+a

theorem positive (p : 0 ≤ a) (s : a < 1) (n : ℕ) : 0 < cost a n := by
  unfold cost
  have : 0 < 1-a := by linarith
  positivity

theorem precision (p : 0 ≤ a) (t : Trace a N w)
    (near : ∀ i j : ℕ, i ≤ N → j ≤ N → |⟪v i,v j⟫ - ⟪w i,w j⟫| ≤ ε)
    (i j : Fin (N+1)) :
    |⟪fresh a v i.val,fresh a v j.val⟫ - diagonal a i.val * delta i j| ≤
      gain a i.val * gain a j.val * ε := by
  rw [← exactGram t i j]
  have l : i.val ≤ N := by omega
  have u : j.val ≤ N := by omega
  cases k : i.val with
  | zero =>
    cases m : j.val with
    | zero => simpa [gain,fresh] using near 0 0 (by omega) (by omega)
    | succ j =>
      simpa [gain,fresh,inner_sub_right,real_inner_smul_right,abs_of_nonneg p] using
        difference (near 0 (j+1) (by omega) (by omega)) (near 0 j (by omega) (by omega)) a
  | succ i =>
    cases m : j.val with
    | zero =>
      simpa [gain,fresh,inner_sub_left,real_inner_smul_left,abs_of_nonneg p] using
        difference (near (i+1) 0 (by omega) (by omega)) (near i 0 (by omega) (by omega)) a
    | succ j =>
      simpa [gain,pow_two,abs_of_nonneg p] using filtered a near (i+1) (j+1) (by omega) (by omega)

theorem necessary [FiniteDimensional ℝ E] (p : 0 ≤ a) (s : a < 1)
    (near : ∀ i j : ℕ, i ≤ j → j ≤ N → |⟪v i,v j⟫ - a^(j-i)| ≤ ε)
    (low : Module.finrank ℝ E ≤ N) : 1 ≤ cost a N * ε := by
  obtain ⟨y,t⟩ := sharp a (by nlinarith) N
  have h (i j : ℕ) (l : i ≤ N) (u : j ≤ N) : |⟪v i,v j⟫ - ⟪y i,y j⟫| ≤ ε := by
    rcases le_total i j with e|e
    · rw [t i j e u]; exact near _ _ e u
    · rw [real_inner_comm,real_inner_comm (y j) (y i),t j i e l]; exact near _ _ e l
  let x := fun i : Fin (N+1) => fresh a v i.val
  have dep : ¬LinearIndependent ℝ x := by
    intro e
    have r := e.fintype_card_le_finrank
    simp only [Fintype.card_fin] at r
    omega
  rw [Fintype.linearIndependent_iff] at dep
  push Not at dep
  obtain ⟨c,zero,j,ne⟩ := dep
  let S := ∑ i, gain a i.val * |c i|
  have gp (i : ℕ) : 0 < gain a i := by unfold gain; split <;> linarith
  have sp : 0 < S := lt_of_lt_of_le (mul_pos (gp j.val) (abs_pos.mpr ne))
    (Finset.single_le_sum (f := fun i : Fin (N+1) => gain a i.val * |c i|)
      (fun i _ => mul_nonneg (gp _).le (abs_nonneg _)) (Finset.mem_univ j))
  have row (i : Fin (N+1)) : diagonal a i.val * |c i| ≤ gain a i.val * ε * S := by
    have z := congrArg (fun b => ⟪x i,b⟫) zero
    simp only [inner_sum,real_inner_smul_right,inner_zero_right] at z
    have e : (∑ k, c k * (⟪x i,x k⟫ - diagonal a i.val * delta i k)) =
        -(c i * diagonal a i.val) := by
      simp [mul_sub,Finset.sum_sub_distrib,z,delta]
    have d : 0 ≤ diagonal a i.val := by unfold diagonal; split <;> nlinarith
    calc
      _ = |∑ k, c k * (⟪x i,x k⟫ - diagonal a i.val * delta i k)| := by
        rw [e,abs_neg,abs_mul,abs_of_nonneg d,mul_comm]
      _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
      _ ≤ _ := by
        unfold S
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro k _
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_left (precision p t h i k) (abs_nonneg (c k))).trans_eq (by ring)
  have first := row 0
  simp [gain,diagonal] at first
  have rest (i : Fin N) : gain a i.succ.val * |c i.succ| ≤ ((1+a)/(1-a)) * (ε*S) := by
    have e := row i.succ
    simp [gain,diagonal] at e ⊢
    rw [div_mul_eq_mul_div,le_div_iff₀ (by linarith : 0 < 1-a)]
    nlinarith only [e]
  have total : S ≤ cost a N * ε * S := by
    have r := Finset.sum_le_sum (s := Finset.univ) (fun i _ => rest i)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at r
    conv_lhs =>
      unfold S
      rw [Fin.sum_univ_succ]
    rw [show gain a (0 : Fin (N+1)).val = 1 by simp [gain],one_mul]
    unfold cost
    linarith
  exact le_of_mul_le_mul_right (by simpa using total) sp

def axis (a : ℝ) (v : ℕ → E) : ℕ → E
  | 0 => v 0
  | j+1 => axis a v j + ((-1:ℝ)^(j+1)/(1-a)) • fresh a v (j+1)

theorem perp (h : Trace a N v) (j : ℕ) (u : j+1 ≤ N) (i : ℕ) (l : i ≤ j) :
    ⟪axis a v i,fresh a v (j+1)⟫ = 0 := by
  induction i with
  | zero => exact past h 0 j (by omega) u
  | succ i ih =>
    rw [axis,inner_add_left,real_inner_smul_left,ih (by omega),
      separate h (i+1) (j+1) (by omega) u]
    ring

theorem alternating (h : Trace a N v) (s : a < 1) (j : ℕ) (u : j ≤ N) (i : ℕ) (l : i ≤ j) :
    ⟪v i,axis a v j⟫ = (-1:ℝ)^i := by
  induction j generalizing i with
  | zero =>
    obtain rfl : i = 0 := by omega
    rw [axis,h 0 0 le_rfl u]; norm_num
  | succ j ih =>
    by_cases m : i = j+1
    · subst i
      have d : v (j+1) = fresh a v (j+1) + a • v j := by rw [fresh,sub_add_cancel]
      have r : ⟪fresh a v (j+1),axis a v j⟫ = 0 := by rw [real_inner_comm,perp h j u j le_rfl]
      rw [axis,d,inner_add_left,real_inner_smul_left,inner_add_right,inner_add_right,
        real_inner_smul_right,real_inner_smul_right,r,size h j u,ih (by omega) j le_rfl,
        past h j j le_rfl u,pow_succ]
      have : 1-a ≠ 0 := by linarith
      field_simp
      ring
    rw [axis,inner_add_right,real_inner_smul_right,past h i j (by omega) u,
      ih (by omega) i (by omega)]
    ring

theorem energy (h : Trace a N v) (s : a < 1) (j : ℕ) (u : j ≤ N) :
    ⟪axis a v j,axis a v j⟫ = cost a j := by
  induction j with
  | zero => rw [axis,h 0 0 le_rfl u]; norm_num [cost]
  | succ j ih =>
    have r : ⟪fresh a v (j+1),axis a v j⟫ = 0 := by rw [real_inner_comm,perp h j u j le_rfl]
    rw [axis,inner_add_left,real_inner_smul_left,inner_add_right,inner_add_right,
      real_inner_smul_right,real_inner_smul_right,r,size h j u,ih (by omega),perp h j u j le_rfl]
    have : 1-a ≠ 0 := by linarith
    have sq : ((-1:ℝ)^(j+1))^2 = 1 := by rw [← pow_mul,mul_comm,pow_mul]; norm_num
    unfold cost
    push_cast
    field_simp
    linear_combination (1-a^2)*sq

open Submodule
open scoped InnerProductSpace

theorem realise [FiniteDimensional ℝ E] (g : ℕ → ℝ)
    (h : ∀ i j : ℕ, i ≤ j → j ≤ N → ⟪v i,v j⟫ = g (j-i)) (m : ℕ) (u : m ≤ N) :
    ∃ U : E ≃ₗᵢ[ℝ] E, ∀ i < m, U (v i) = v (i+1) := by
  induction m with
  | zero => exact ⟨LinearIsometryEquiv.refl ℝ E,fun i hi => by omega⟩
  | succ m ih =>
    obtain ⟨U,t⟩ := ih (by omega)
    have z := h m m le_rfl (by omega)
    have y := h (m+1) (m+1) le_rfl u
    rw [real_inner_self_eq_norm_sq,Nat.sub_self] at z y
    have eq : ‖U (v m)‖ = ‖v (m+1)‖ := by
      rw [U.norm_map]
      nlinarith [norm_nonneg (v m),norm_nonneg (v (m+1))]
    let R := (ℝ ∙ (U (v m) - v (m+1)))ᗮ.reflection
    refine ⟨U.trans R,?_⟩
    intro i hi
    change R (U (v i)) = _
    by_cases e : i = m
    · subst i; exact reflection_sub eq
    have l : i < m := by omega
    rw [← t i l]
    apply reflection_mem_subspace_eq_self
    rw [mem_orthogonal_singleton_iff_inner_left,inner_sub_right,U.inner_map_map,t i l,
      h i m (by omega) (by omega),h (i+1) (m+1) (by omega) u,Nat.succ_sub_succ_eq_sub,sub_self]

theorem boundary (N : ℕ) (p : 0 ≤ a) (s : a < 1) :
    ∃ (K : Submodule ℝ (EuclideanSpace ℝ (Fin (N+1)))) (_ : Module.finrank ℝ K ≤ N)
      (U : K ≃ₗᵢ[ℝ] K) (x : K), ∀ k ≤ N, |⟪x,U^[k] x⟫ - a^k| = (cost a N)⁻¹ := by
  obtain ⟨y,t⟩ := sharp a (by nlinarith) N
  let b := axis a y N
  let K := LinearMap.ker (innerSL ℝ b).toLinearMap
  have d := positive p s N
  have bb : ⟪b,b⟫ = cost a N := energy t s N le_rfl
  have low : Module.finrank ℝ K ≤ N := by
    have ne : K ≠ ⊤ := by
      intro top
      have bad : b ∈ K := top.symm ▸ Submodule.mem_top
      change ⟪b,b⟫ = 0 at bad
      linarith
    have m := Submodule.finrank_lt ne
    simpa using m
  let cut := fun i : ℕ => y i - ((-1:ℝ)^i / cost a N) • b
  have mem (i : ℕ) (l : i ≤ N) : cut i ∈ K := by
    change ⟪b,cut i⟫ = 0
    unfold cut
    rw [inner_sub_right,real_inner_smul_right,bb,real_inner_comm,alternating t s N le_rfl i l,
      div_mul_cancel₀ _ d.ne',sub_self]
  let z : ℕ → K := fun i => ⟨cut (min i N),mem _ (min_le_right _ _)⟩
  let g := fun i : ℕ => a^i - (-1:ℝ)^i / cost a N
  have gram (i j : ℕ) (l : i ≤ j) (u : j ≤ N) : ⟪z i,z j⟫ = g (j-i) := by
    change ⟪cut (min i N),cut (min j N)⟫ = _
    rw [min_eq_left (by omega : i ≤ N),min_eq_left u]
    have f : ⟪b,y j⟫ = (-1:ℝ)^j := by rw [real_inner_comm]; exact alternating t s N le_rfl j u
    have e : ⟪y i,b⟫ = (-1:ℝ)^i := alternating t s N le_rfl i (by omega)
    have m : (-1:ℝ)^i * (-1)^j = (-1)^(j-i) := by
      rw [← pow_add,show i+j = 2*i+(j-i) by omega,pow_add,pow_mul]
      norm_num
    unfold cut g
    rw [inner_sub_left,real_inner_smul_left,inner_sub_right,inner_sub_right,
      real_inner_smul_right,real_inner_smul_right,t i j l u,e,f,bb,← m]
    field_simp
    ring
  obtain ⟨U,r⟩ := realise g gram N le_rfl
  refine ⟨K,low,U,z 0,?_⟩
  intro k l
  have e : U^[k] (z 0) = z k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply',ih (by omega),r _ l]
  rw [e,gram 0 k (by omega) l,Nat.sub_zero]
  unfold g
  rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_div,abs_pow,abs_neg,abs_one,one_pow,abs_of_pos d,one_div]

theorem orbitLower [FiniteDimensional ℝ E] (U : E ≃ₗᵢ[ℝ] E) (x : E)
    (p : 0 ≤ a) (s : a < 1) (low : Module.finrank ℝ E ≤ N)
    (near : ∀ k ≤ N, |⟪x,U^[k] x⟫ - a^k| ≤ ε) : (cost a N)⁻¹ ≤ ε := by
  rw [inv_eq_one_div,div_le_iff₀ (positive p s N),mul_comm]
  apply necessary (v := fun k => U^[k] x) p s _ low
  intro i j l u
  induction i generalizing j with
  | zero => simpa using near j u
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j =>
      simp only [Function.iterate_succ_apply',U.inner_map_map,Nat.succ_sub_succ_eq_sub]
      exact ih j (by omega) (by omega)

theorem threshold (N : ℕ) (p : 0 ≤ a) (s : a < 1) (ε : ℝ) :
    (∃ (K : Submodule ℝ (EuclideanSpace ℝ (Fin (N+1)))) (_ : Module.finrank ℝ K = N)
      (U : K ≃ₗᵢ[ℝ] K) (x : K), ∀ k ≤ N, |⟪x,U^[k] x⟫ - a^k| ≤ ε) ↔
      (cost a N)⁻¹ ≤ ε := by
  constructor
  · rintro ⟨K,d,U,x,h⟩
    exact orbitLower U x p s d.le h
  intro e
  obtain ⟨K,d,U,x,h⟩ := boundary N p s
  have eq : Module.finrank ℝ K = N := by
    by_contra ne
    have l := orbitLower U x p s (N := N-1) (by omega)
      (ε := (cost a N)⁻¹) (fun k u => (h k (by omega)).le)
    have t : cost a (N-1) < cost a N := by
      unfold cost
      have j : 0 < (1+a)/(1-a) := div_pos (by linarith) (by linarith)
      exact add_lt_add_right (mul_lt_mul_of_pos_right (by exact_mod_cast (show N-1 < N by omega)) j) _
    exact (not_lt.mpr l) (by simpa only [one_div] using one_div_lt_one_div_of_lt (positive p s _) t)
  exact ⟨K,eq,U,x,fun k u => (h k u).trans_le e⟩

theorem exampleCost : (cost (1/20) 100)⁻¹ = 19/2119 := by norm_num [cost]

end
end DeepThought.DecayThreshold
