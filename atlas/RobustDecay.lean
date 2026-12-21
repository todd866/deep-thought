import SilentDilation
import ScalarReturn
namespace DeepThought.RobustDecay
open DeepThought.SilentDilation DeepThought.ScalarReturn
open scoped RealInnerProductSpace
noncomputable section
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable {a ε : ℝ} {N : ℕ} {v : ℕ → E} {w : ℕ → F}

theorem difference {x y u v : ℝ} (h : |x-y| ≤ ε) (k : |u-v| ≤ ε) (a : ℝ) :
    |(x-a*u)-(y-a*v)| ≤ (1+|a|)*ε := by
  rw [show x-a*u-(y-a*v) = (x-y) - a*(u-v) by ring,add_mul,one_mul]
  exact (abs_sub _ _).trans (add_le_add h (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left k (abs_nonneg _)))

theorem filtered (a : ℝ)
    (h : ∀ i j : ℕ, i ≤ N → j ≤ N → |⟪v i,v j⟫ - ⟪w i,w j⟫| ≤ ε)
    (i j : ℕ) (l : i ≤ N) (u : j ≤ N) :
    |⟪fresh a v i,fresh a v j⟫ - ⟪fresh a w i,fresh a w j⟫| ≤ (1+|a|)^2*ε := by
  have weak (x y : ℝ) (b : |x-y| ≤ ε) : |x-y| ≤ (1+|a|)*ε := by
    have p := (abs_nonneg _).trans b
    nlinarith [mul_nonneg (abs_nonneg a) p]
  have row (k : ℕ) (t : k ≤ N) :
      |⟪v k,fresh a v j⟫ - ⟪w k,fresh a w j⟫| ≤ (1+|a|)*ε := by
    cases j with
    | zero => exact weak _ _ (h k 0 t u)
    | succ j =>
      rw [fresh,fresh,inner_sub_right,inner_sub_right,real_inner_smul_right,real_inner_smul_right]
      exact difference (h k _ t u) (h k _ t (by omega)) a
  rw [pow_two,mul_assoc]
  cases i with
  | zero =>
    have r := row 0 l
    exact (by simpa [fresh] using difference r (show |(0:ℝ)-0| ≤ (1+|a|)*ε by
      simpa using (abs_nonneg _).trans r) a)
  | succ i =>
    simp only [show fresh a v (i+1) = v (i+1)-a • v i by rfl,
      show fresh a w (i+1) = w (i+1)-a • w i by rfl,inner_sub_left,real_inner_smul_left]
    exact difference (row _ l) (row i (by omega)) a

def diagonal (a : ℝ) (k : ℕ) := if k = 0 then (1:ℝ) else 1-a^2

theorem exactGram (h : Trace a N w) (i j : Fin (N+1)) :
    ⟪fresh a w i.val,fresh a w j.val⟫ = diagonal a i.val * delta i j := by
  by_cases e : i = j
  · subst j
    rw [delta,ite_eq_left rfl,mul_one]
    cases t : i.val with
    | zero => rw [fresh,h 0 0 le_rfl (by omega)]; simp [diagonal]
    | succ k => rw [size h k (by omega)]; simp [diagonal]
  rw [delta,ite_eq_right e,mul_zero]
  rcases lt_or_gt_of_ne e with l|l
  · exact separate h _ _ l (by omega)
  · rw [real_inner_comm]
    exact separate h _ _ l (by omega)

theorem dimension [FiniteDimensional ℝ E] (small : a^2 < 1)
    (budget : ((N:ℝ)+1)*((1+|a|)^2*ε) < 1-a^2)
    (near : ∀ i j : ℕ, i ≤ j → j ≤ N → |⟪v i,v j⟫ - a^(j-i)| ≤ ε) :
    N+1 ≤ Module.finrank ℝ E := by
  obtain ⟨y,t⟩ := sharp a small N
  have h (i j : ℕ) (l : i ≤ N) (u : j ≤ N) : |⟪v i,v j⟫ - ⟪y i,y j⟫| ≤ ε := by
    rcases le_total i j with e|e
    · rw [t i j e u]; exact near _ _ e u
    · rw [real_inner_comm,real_inner_comm (y j) (y i),t j i e l]; exact near _ _ e l
  let x := fun i : Fin (N+1) => fresh a v i.val
  let p := fun i : Fin (N+1) => (diagonal a i.val)⁻¹ • (innerSL ℝ (x i)).toLinearMap
  have pos : 0 < 1-a^2 := by linarith
  have lim : ((N+1:ℕ):ℝ)*((1+|a|)^2*ε/(1-a^2)) < 1 := by
    rw [← mul_div_assoc,div_lt_iff₀ pos,one_mul]
    push_cast
    exact budget
  have ind := ScalarReturn.separate x p _ lim (by
    intro i j
    have r := filtered a h i.val j.val (by omega) (by omega)
    rw [exactGram t i j] at r
    have d : 1-a^2 ≤ diagonal a i.val := by unfold diagonal; split <;> nlinarith
    have nz := pos.trans_le d
    change |(diagonal a i.val)⁻¹ * ⟪x i,x j⟫ - delta i j| ≤ _
    rw [← inv_mul_cancel_left₀ nz.ne' (delta i j),← mul_sub,abs_mul,abs_inv,abs_of_pos nz,← div_eq_inv_mul]
    exact (div_le_div_of_nonneg_right r nz.le).trans (div_le_div_of_nonneg_left ((abs_nonneg _).trans r) pos d))
  simpa using ind.fintype_card_le_finrank

theorem measured [FiniteDimensional ℝ E] (U : E ≃ₗᵢ[ℝ] E) (x : E) (readout : ℕ → ℝ)
    (err fit : ℝ) (small : a^2 < 1)
    (budget : ((N:ℝ)+1)*((1+|a|)^2*(err+fit)) < 1-a^2)
    (instrument : ∀ k ≤ N, |⟪x,U^[k] x⟫ - readout k| ≤ err)
    (model : ∀ k ≤ N, |readout k - a^k| ≤ fit) :
    N+1 ≤ Module.finrank ℝ E := by
  apply dimension (v := fun i => U^[i] x) small budget
  intro i j l u
  induction i generalizing j with
  | zero =>
    rw [Nat.sub_zero,Function.iterate_zero_apply]
    exact (abs_sub_le _ (readout j) _).trans (add_le_add (instrument j u) (model j u))
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j =>
      simp only [Function.iterate_succ_apply',U.inner_map_map,Nat.succ_sub_succ_eq_sub]
      exact ih j (by omega) (by omega)

theorem hundred [FiniteDimensional ℝ E] (U : E ≃ₗᵢ[ℝ] E) (x : E) (readout : ℕ → ℝ)
    (instrument : ∀ k ≤ 100, |⟪x,U^[k] x⟫ - readout k| ≤ 4/1000)
    (model : ∀ k ≤ 100, |readout k - (1/20:ℝ)^k| ≤ 4/1000) :
    101 ≤ Module.finrank ℝ E := by
  exact measured (N := 100) (a := 1/20) U x readout (4/1000) (4/1000)
    (by norm_num) (by norm_num) instrument model

theorem exactMinimum (N : ℕ) (a : ℝ) (small : a^2 < 1) (ε : ℝ) (nonneg : 0 ≤ ε) :
    ∃ (U : EuclideanSpace ℝ (Fin (N+1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (N+1)))
      (x : EuclideanSpace ℝ (Fin (N+1))), ∀ k ≤ N, |⟪x,U^[k] x⟫ - a^k| ≤ ε := by
  obtain ⟨U,x,h⟩ := exactOrbit a small N
  exact ⟨U,x,fun k l => by rw [h k l,sub_self,abs_zero]; exact nonneg⟩

def clipped (k : ℕ) : ℝ := if k < 2 then (1/20:ℝ)^k else 0

theorem lostTail (k : ℕ) : |clipped k - (1/20:ℝ)^k| ≤ 1/400 := by
  unfold clipped
  split
  · norm_num
  next l =>
    rw [zero_sub,abs_neg,abs_of_nonneg (by positivity)]
    have b := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/20) (by norm_num) (show 2 ≤ k by omega)
    norm_num at b
    exact b

theorem clippedCertificate [FiniteDimensional ℝ E] (U : E ≃ₗᵢ[ℝ] E) (x : E)
    (instrument : ∀ k ≤ 100, |⟪x,U^[k] x⟫ - clipped k| ≤ 6/1000) :
    101 ≤ Module.finrank ℝ E := by
  exact measured (N := 100) (a := 1/20) U x clipped (6/1000) (1/400)
    (by norm_num) (by norm_num) instrument (fun k _ => lostTail k)

theorem clippedFeasible :
    ∃ (U : EuclideanSpace ℝ (Fin 101) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 101))
      (x : EuclideanSpace ℝ (Fin 101)), ∀ k ≤ 100, |⟪x,U^[k] x⟫ - clipped k| ≤ 6/1000 := by
  obtain ⟨U,x,h⟩ := exactOrbit (1/20) (by norm_num) 100
  refine ⟨U,x,fun k l => ?_⟩
  rw [h k l,abs_sub_comm]
  exact (lostTail k).trans (by norm_num)

end
end DeepThought.RobustDecay
