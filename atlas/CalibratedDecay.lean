import DecayThreshold
namespace DeepThought.CalibratedDecay
open DeepThought.SilentDilation DeepThought.DecayThreshold
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {a ε : ℝ} {N : ℕ} {v : ℕ → E}

-- Prescribe arbitrary bounded inner products with the exact reference orbit.
theorem dual (t : Trace a N v) (p : 0 ≤ a) (s : a < 1)
    (b : ℕ → ℝ) (h : ∀ i, |b i| ≤ 1) (j : ℕ) (u : j ≤ N) :
    ∃ z : E, (∀ i ≤ j, ⟪v i,z⟫ = b i) ∧ ⟪z,z⟫ ≤ cost a j ∧
      ∀ k, j ≤ k → k+1 ≤ N → ⟪z,fresh a v (k+1)⟫ = 0 := by
  induction j with
  | zero =>
    refine ⟨b 0 • v 0,?_,?_,?_⟩
    · intro i l
      obtain rfl : i = 0 := by omega
      rw [real_inner_smul_right,t 0 0 le_rfl u]; simp
    · rw [real_inner_smul_left,real_inner_smul_right,t 0 0 le_rfl u]
      simp [cost]
      nlinarith [abs_le.mp (h 0)]
    · intro k l m
      rw [real_inner_smul_left,past t 0 k l m,mul_zero]
  | succ j ih =>
    obtain ⟨z,r,d,o⟩ := ih (by omega)
    let c := (b (j+1)-a*b j)/(1-a^2)
    have nz : 0 < 1-a^2 := by nlinarith
    refine ⟨z+c • fresh a v (j+1),?_,?_,?_⟩
    · intro i l
      rw [inner_add_right,real_inner_smul_right]
      by_cases e : i = j+1
      · subst i
        have f := o j le_rfl u
        rw [real_inner_comm,fresh,inner_sub_left,real_inner_smul_left,r j le_rfl] at f
        have q : ⟪v (j+1),fresh a v (j+1)⟫ = 1-a^2 := by
          have q := size t j u
          rw [show fresh a v (j+1) = v (j+1)-a • v j by rfl] at q
          rw [inner_sub_left,real_inner_smul_left] at q
          have m := past t j j le_rfl u
          rw [fresh] at m ⊢
          rw [m,mul_zero,sub_zero] at q
          exact q
        rw [q]
        unfold c
        rw [div_mul_cancel₀ _ nz.ne']
        linarith
      rw [r i (by omega),past t i j (by omega) u,mul_zero,add_zero]
    · have f : ⟪fresh a v (j+1),z⟫ = 0 := by rw [real_inner_comm,o j le_rfl u]
      rw [inner_add_left,real_inner_smul_left,inner_add_right,inner_add_right,
        real_inner_smul_right,real_inner_smul_right,f,o j le_rfl u,size t j u]
      have bnd : |b (j+1)-a*b j| ≤ 1+a := by
        refine (abs_sub _ _).trans (add_le_add (h _) ?_)
        rw [abs_mul,abs_of_nonneg p]
        simpa using mul_le_mul_of_nonneg_left (h j) p
      have q : c*(c*(1-a^2)) ≤ (1+a)/(1-a) := by
        unfold c
        rw [div_mul_cancel₀ _ nz.ne',div_mul_eq_mul_div,div_le_div_iff₀ nz (by linarith : 0 < 1-a)]
        have k := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) bnd 2)
          (by linarith : 0 ≤ 1-a)
        rw [sq_abs] at k
        linarith
      unfold cost at *
      push_cast
      linarith
    · intro k l m
      rw [inner_add_left,real_inner_smul_left,o k (by omega) m,separate t (j+1) (k+1) (by omega) m]
      ring

theorem lower [FiniteDimensional ℝ E] (p : 0 ≤ a) (s : a < 1) (e : 0 ≤ ε)
    (unit : ∀ i ≤ N, ⟪v i,v i⟫ = 1)
    (near : ∀ i j : ℕ, i ≤ j → j ≤ N → |⟪v i,v j⟫ - a^(j-i)| ≤ ε)
    (low : Module.finrank ℝ E ≤ N) :
    (N:ℝ)+1 ≤ cost a N * ε * N := by
  obtain ⟨y,t⟩ := sharp a (by nlinarith) N
  let x := fun i : Fin (N+1) => v i.val
  have dep : ¬LinearIndependent ℝ x := by
    intro ind
    have r := ind.fintype_card_le_finrank
    simp only [Fintype.card_fin] at r
    omega
  rw [Fintype.linearIndependent_iff] at dep
  push Not at dep
  obtain ⟨c,zero,j,ne⟩ := dep
  let S := ∑ i, |c i|
  have sp : 0 < S := lt_of_lt_of_le (abs_pos.mpr ne)
    (Finset.single_le_sum (f := fun i => |c i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j))
  let b := fun i : ℕ => if l : i ≤ N then (if c ⟨i,by omega⟩ < 0 then (-1:ℝ) else 1) else 0
  have bh (i : ℕ) : |b i| ≤ 1 := by unfold b; split_ifs <;> norm_num
  obtain ⟨z,r,d,_⟩ := dual t p s b bh N le_rfl
  let w := ∑ i, c i • y i.val
  have wz : ⟪w,z⟫ = S := by
    unfold w S
    rw [sum_inner]
    apply Finset.sum_congr rfl
    intro i _
    rw [real_inner_smul_left,r _ (by omega)]
    simp only [b,dite_eq_left (show i.val ≤ N by omega),Fin.eta]
    split
    · rename_i h
      rw [abs_of_neg h]; ring
    · rename_i h
      rw [abs_of_nonneg (le_of_not_gt h),mul_one]
  have cs := (real_inner_mul_inner_self_le w z).trans (mul_le_mul_of_nonneg_left d real_inner_self_nonneg)
  rw [wz] at cs
  have row (i : Fin (N+1)) : |⟪y i.val,w⟫| ≤ (S-|c i|)*ε := by
    have q := congrArg (fun u => ⟪x i,u⟫) zero
    simp only [inner_sum,real_inner_smul_right,inner_zero_right] at q
    have eq : ⟪y i.val,w⟫ = ∑ k, c k * (⟪y i.val,y k.val⟫ - ⟪x i,x k⟫) := by
      simp only [w,inner_sum,real_inner_smul_right,mul_sub,Finset.sum_sub_distrib,q,sub_zero]
    rw [eq]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    rw [show S-|c i| = ∑ k, (|c k| - if i = k then |c i| else 0) by simp [Finset.sum_sub_distrib,S],
      Finset.sum_mul]
    apply Finset.sum_le_sum
    intro k _
    by_cases m : i = k
    · subst k
      rw [show ⟪x i,x i⟫ = 1 from unit _ (by omega),t i.val i.val le_rfl (by omega)]
      simp
    rw [abs_mul,ite_eq_right m,sub_zero,abs_sub_comm]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    unfold x
    rcases le_total i.val k.val with l|l
    · rw [t _ _ l (by omega)]; exact near _ _ l (by omega)
    · rw [real_inner_comm,real_inner_comm (y k.val) (y i.val),t _ _ l (by omega)]
      exact near _ _ l (by omega)
  have up : ⟪w,w⟫ ≤ (S*S - ∑ i, |c i|^2)*ε := by
    calc
      _ = ∑ i, c i * ⟪y i.val,w⟫ := by conv_lhs => unfold w; rw [sum_inner]; simp only [real_inner_smul_left]
      _ ≤ ∑ i, |c i| * ((S-|c i|)*ε) := by
        apply Finset.sum_le_sum
        intro i _
        exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (row i) (abs_nonneg _))
      _ = _ := by simp only [← mul_assoc,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,pow_two,S]
  have cauchy := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin (N+1) => (1:ℝ)) (fun i => |c i|)
  have sq : S*S ≤ ((N:ℝ)+1) * ∑ i, |c i|^2 := by simpa [S,pow_two] using cauchy
  have cap : ((N:ℝ)+1)*⟪w,w⟫ ≤ (N:ℝ)*S*S*ε := by
    have l := mul_le_mul_of_nonneg_left up (show 0 ≤ (N:ℝ)+1 by positivity)
    linarith [mul_le_mul_of_nonneg_right sq e]
  apply le_of_mul_le_mul_right _ (mul_pos sp sp)
  linarith [mul_le_mul_of_nonneg_left cap (positive p s N).le,
    mul_le_mul_of_nonneg_left cs (show 0 ≤ (N:ℝ)+1 by positivity)]

theorem calibratedLower [FiniteDimensional ℝ E] (U : E ≃ₗᵢ[ℝ] E) (x : E) (unit : ⟪x,x⟫ = 1)
    (p : 0 ≤ a) (s : a < 1) (e : 0 ≤ ε) (low : Module.finrank ℝ E ≤ N)
    (near : ∀ k ≤ N, |⟪x,U^[k] x⟫ - a^k| ≤ ε) :
    (N:ℝ)+1 ≤ cost a N * ε * N := by
  apply lower (v := fun k => U^[k] x) p s e _ _ low
  · intro i hi
    induction i with
    | zero => exact unit
    | succ i ih => rw [Function.iterate_succ_apply',U.inner_map_map]; exact ih (by omega)
  · intro i j l u
    induction i generalizing j with
    | zero => simpa using near j u
    | succ i ih =>
      cases j with
      | zero => omega
      | succ j =>
        simp only [Function.iterate_succ_apply',U.inner_map_map,Nat.succ_sub_succ_eq_sub]
        exact ih j (by omega) (by omega)

theorem scalePair (r : ℝ) (x y : E) : ⟪r • x,r • y⟫ = r*r*⟪x,y⟫ := by
  rw [real_inner_smul_left,real_inner_smul_right,mul_assoc]

theorem calibratedUpper (N : ℕ) (n : 0 < N) (p : 0 ≤ a) (s : a < 1) :
    ∃ (K : Submodule ℝ (EuclideanSpace ℝ (Fin (N+1)))) (_ : Module.finrank ℝ K ≤ N)
      (U : K ≃ₗᵢ[ℝ] K) (x : K), ⟪x,x⟫ = 1 ∧
      ∀ k ≤ N, |⟪x,U^[k] x⟫ - a^k| ≤ (1-a)/N := by
  obtain ⟨K,d,U,y,h⟩ := boundary N p s
  let D := ⟪y,y⟫
  have dn : 0 < (N:ℝ) := by exact_mod_cast n
  have pa : 0 < 1-a := by linarith
  have C : 1 < cost a N := by
    unfold cost
    exact lt_add_of_pos_right _ (by positivity)
  have z : |D-1| = (cost a N)⁻¹ := by simpa [D] using h 0 (by omega)
  have m : 1-(cost a N)⁻¹ ≤ D := by linarith [(abs_le.mp z.le).1]
  have pd : 0 < D := by linarith [inv_lt_one_of_one_lt₀ C]
  let r := Real.sqrt D⁻¹
  have rr : r*r = D⁻¹ := by rw [← pow_two]; exact Real.sq_sqrt (by positivity)
  have scaled (k : ℕ) : ⟪r • y,U^[k] (r • y)⟫ = ⟪y,U^[k] y⟫ / D := by
    have u : U^[k] (r • y) = r • (U^[k] y) := by
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,map_smul]
    rw [u]
    exact (scalePair r y (U^[k] y)).trans (by rw [rr,div_eq_inv_mul])
  have unit : ⟪r • y,r • y⟫ = 1 := (scaled 0).trans (div_self pd.ne')
  refine ⟨K,d,U,r • y,unit,?_⟩
  intro k l
  cases k with
  | zero => rw [Function.iterate_zero_apply,unit,pow_zero,sub_self,abs_zero]; positivity
  | succ k =>
    rw [scaled,div_sub' pd.ne',abs_div,abs_of_pos pd,div_le_iff₀ pd]
    have r1 := abs_sub_le ⟪y,U^[k+1] y⟫ (a^(k+1)) (D*a^(k+1))
    have r2 : |a^(k+1)-D*a^(k+1)| ≤ (cost a N)⁻¹*a := by
      rw [abs_sub_comm,← sub_one_mul,abs_mul,z,abs_of_nonneg (pow_nonneg p _)]
      exact mul_le_mul_of_nonneg_left (pow_le_of_le_one p s.le (by omega)) (inv_nonneg.mpr (positive p s N).le)
    have r3 := mul_le_mul_of_nonneg_left m (show 0 ≤ (1-a)/(N:ℝ) by positivity)
    have eq : (1-a)/(N:ℝ)*(1-(cost a N)⁻¹) = (cost a N)⁻¹ + (cost a N)⁻¹*a := by
      have pc := positive p s N
      field_simp
      unfold cost
      field_simp
      ring
    rw [eq] at r3
    linarith [h (k+1) l]

theorem quietThreshold (n : 0 < N) (e : 0 ≤ ε) :
    (∃ (K : Submodule ℝ (EuclideanSpace ℝ (Fin (N+1)))) (_ : Module.finrank ℝ K ≤ N)
      (U : K ≃ₗᵢ[ℝ] K) (x : K), ⟪x,x⟫ = 1 ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ N → |⟪x,U^[k] x⟫| ≤ ε) ↔ 1/(N:ℝ) ≤ ε := by
  constructor
  · rintro ⟨K,d,U,x,t,h⟩
    have r := calibratedLower U x t (a := 0) le_rfl (by norm_num) e d (by
      intro k l
      cases k with
      | zero => rw [Function.iterate_zero_apply,t,pow_zero,sub_self,abs_zero]; exact e
      | succ j => simpa using h _ (by omega : 1 ≤ j+1) l)
    simp only [cost,add_zero,sub_zero,div_one,mul_one] at r
    rw [div_le_iff₀ (by positivity : 0 < (N:ℝ))]
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 1+(N:ℝ))
    linarith
  · intro l
    obtain ⟨K,d,U,x,t,h⟩ := calibratedUpper N n (a := 0) le_rfl (by norm_num)
    refine ⟨K,d,U,x,t,?_⟩
    intro k hk u
    have m := h k u
    rw [zero_pow (by omega : k ≠ 0),sub_zero,sub_zero] at m
    exact m.trans l

theorem hundred [FiniteDimensional ℝ E] (U : E ≃ₗᵢ[ℝ] E) (x : E) (unit : ⟪x,x⟫ = 1)
    (low : Module.finrank ℝ E ≤ 100) (e : 0 ≤ ε)
    (near : ∀ k ≤ 100, |⟪x,U^[k] x⟫ - (1/20:ℝ)^k| ≤ ε) : 1919/211900 ≤ ε := by
  have r := calibratedLower U x unit (a := 1/20) (by norm_num) (by norm_num) e low near
  norm_num [cost] at r
  linarith

end
end DeepThought.CalibratedDecay
