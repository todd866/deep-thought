import PhaseFrontier
namespace DeepThought.PhasePool
open DeepThought.PhaseMargin DeepThought.PhaseFrontier
noncomputable section
variable {ι : Type} [Fintype ι]
abbrev Modes (ι : Type) [Fintype ι] := EuclideanSpace ℝ ι

def Feasible (L : ℝ) (k : Modes ι) : Prop :=
  ∃ (V : C(Domain,ℂ)) (H : C(Domain,Modes ι)),
    (∀ z, V (0,z) = 1) ∧ (∀ z, V (1,z) = (z:ℂ)) ∧
    (∀ p, ‖V p‖^2 + ‖H p‖^2 = 1) ∧
    ∀ z (s t : unitInterval), ‖V (s,z)-V (t,z)‖ ≤ L*|(s:ℝ)-t| ∧
      ∀ i, |H (s,z) i - H (t,z) i| ≤ k i * |(s:ℝ)-t|

theorem radial (k x y : Modes ι) (d : ℝ) (hd : 0 ≤ d)
    (rate : ∀ i, |x i-y i| ≤ k i*d) :
    |‖x‖-‖y‖| ≤ ‖k‖*d := by
  apply (abs_norm_sub_norm_le x y).trans
  have q : ‖x-y‖^2 ≤ (‖k‖*d)^2 := by
    rw [mul_pow,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    have h := pow_le_pow_left₀ (abs_nonneg _) (rate i) 2
    simpa [Real.norm_eq_abs,mul_pow] using h
  nlinarith [mul_nonneg (norm_nonneg k) hd,norm_nonneg (x-y)]

theorem pooledLower (L : ℝ) (k : Modes ι) (hl : 0 < L) (hk : 0 < ‖k‖)
    (ok : Feasible L k) : (2/L)^2 + (2/‖k‖)^2 ≤ 1 := by
  obtain ⟨V,H,s,f,e,h⟩ := ok
  apply necessary V (fun p => ‖H p‖) _ _ (by positivity) (by positivity) s f e
  · intro z u v
    rw [div_mul_eq_mul_div,div_le_iff₀ hl]
    nlinarith [(h z u v).1]
  · intro z u v
    rw [div_mul_eq_mul_div,div_le_iff₀ hk]
    have r := radial k (H (u,z)) (H (v,z)) _ (abs_nonneg _) (h z u v).2
    nlinarith

theorem pooledUpper (L : ℝ) (k : Modes ι) (hl : 0 < L) (hk : 0 < ‖k‖)
    (nn : ∀ i, 0 ≤ k i) (bound : (2/L)^2 + (2/‖k‖)^2 ≤ 1) :
    ∃ (V : C(Domain,ℂ)) (H : C(Domain,ℝ)),
      (∀ z, V (0,z) = 1) ∧ (∀ z, V (1,z) = (z:ℂ)) ∧
      (∀ p, ‖V p‖^2 + ‖(H p / ‖k‖) • k‖^2 = 1) ∧
      ∀ z (s t : unitInterval), ‖V (s,z)-V (t,z)‖ ≤ L*|(s:ℝ)-t| ∧
        ∀ i, |((H (s,z) / ‖k‖) • k) i - ((H (t,z) / ‖k‖) • k) i| ≤ k i * |(s:ℝ)-t| := by
  let a := Real.sqrt (1-(2/‖k‖)^2)
  have sq := Real.sq_sqrt (show 0 ≤ 1-(2/‖k‖)^2 by nlinarith [sq_nonneg (2/L)])
  have lo : 2/L ≤ a := by unfold a; nlinarith [Real.sqrt_nonneg (1-(2/‖k‖)^2)]
  obtain ⟨V,H,s,f,e,g⟩ := sufficesOnBoundary (lt_of_lt_of_le (by positivity) lo)
    (show 0 < 2/‖k‖ by positivity) (by unfold a; linarith)
  refine ⟨V,H,s,f,?_,?_⟩
  · intro p
    rw [norm_smul,Real.norm_eq_abs,abs_div,abs_of_pos hk,div_mul_cancel₀ _ hk.ne',sq_abs,e]
  intro z u v
  obtain ⟨l,r⟩ := g z u v
  constructor
  · have h := (mul_le_mul_of_nonneg_right lo (norm_nonneg _)).trans l
    rw [div_mul_eq_mul_div,div_le_iff₀ hl] at h
    nlinarith
  · intro i
    rw [div_mul_eq_mul_div,div_le_iff₀ hk] at r
    change |H (u,z)/‖k‖ * k i - H (v,z)/‖k‖ * k i| ≤ _
    rw [← sub_mul,← sub_div,abs_mul,abs_of_nonneg (nn i),abs_div,abs_of_pos hk,mul_comm]
    apply mul_le_mul_of_nonneg_left _ (nn i)
    rw [div_le_iff₀ hk]
    nlinarith

theorem criterion (L : ℝ) (k : Modes ι) (hl : 0 < L) (hk : 0 < ‖k‖)
    (nn : ∀ i, 0 ≤ k i) :
    Feasible L k ↔ (2/L)^2 + (2/‖k‖)^2 ≤ 1 := by
  refine ⟨pooledLower L k hl hk,fun h => ?_⟩
  obtain ⟨V,H,s,f,e,g⟩ := pooledUpper L k hl hk nn h
  exact ⟨V,⟨fun p => (H p / ‖k‖) • k,by fun_prop⟩,s,f,e,g⟩

theorem fixedBudget {κ : Type} [Fintype κ] (L : ℝ) (k : Modes ι) (j : Modes κ)
    (hl : 0 < L) (hk : 0 < ‖k‖) (nk : ∀ i, 0 ≤ k i) (nj : ∀ i, 0 ≤ j i)
    (same : ∑ i, k i ^ 2 = ∑ i, j i ^ 2) :
    Feasible L k ↔ Feasible L j := by
  have eq : ‖k‖ = ‖j‖ := by
    have q : ‖k‖^2 = ‖j‖^2 := by
      simpa [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs] using same
    nlinarith [norm_nonneg j]
  rw [criterion L k hl hk nk,criterion L j hl (eq ▸ hk) nj,eq]

theorem equalRates (L r : ℝ) (k : Modes ι) (hl : 0 < L) (hr : 0 < r)
    (n : 0 < Fintype.card ι) (same : ∀ i, k i = r) :
    Feasible L k ↔ (2/L)^2 + 4 / ((Fintype.card ι:ℝ) * r^2) ≤ 1 := by
  have e : ‖k‖^2 = (Fintype.card ι:ℝ) * r^2 := by
    simp [EuclideanSpace.norm_sq_eq,same,Real.norm_eq_abs]
  have hk : 0 < ‖k‖ := by
    have p : 0 < (Fintype.card ι:ℝ) * r^2 := by positivity
    nlinarith [norm_nonneg k]
  rw [criterion L k hl hk (fun i => by rw [same]; exact hr.le),div_pow 2 ‖k‖,e]
  norm_num

theorem eight (n : ℕ) (hn : 0 < n) (k : Modes (Fin n)) (same : ∀ i, k i = 1) :
    Feasible 3 k ↔ 8 ≤ n := by
  rw [equalRates 3 1 k (by norm_num) (by norm_num) (by simpa) same,Fintype.card_fin,
    one_pow,mul_one,← le_sub_iff_add_le',div_le_iff₀ (by positivity : 0 < (n:ℝ))]
  constructor
  · intro h
    by_contra! bad
    have c : (n:ℝ) ≤ 7 := by exact_mod_cast (show n ≤ 7 by omega)
    linarith
  · intro h
    have c : (8:ℝ) ≤ n := by exact_mod_cast h
    linarith
end
end DeepThought.PhasePool
