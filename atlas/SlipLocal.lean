import SlipDrive
namespace DeepThought.SlipLocal
open Finset SlipSwitch SlipGate SlipSignal SlipDrive SlipSpread
open SlipLift (X error shift lift)
open SlipHelpers (err)
open SlipThreshold (wind)
noncomputable section
variable {n : ℕ} [NeZero n]

omit [NeZero n] in
theorem crossing (γ : Path (center (start n)) (center (finish n))) (o : Sites n) :
    ∃ t, signal (γ t) o = 1/2 := by
  cases o with
  | inl i =>
    let f := fun t => (γ t).1 i
    have c : Continuous f := (continuous_apply i).comp γ.continuous.fst
    obtain ⟨t,ht⟩ := intermediate_value_univ 0 1 c
      (show (-1/6:ℝ) ∈ Set.Icc (f 0) (f 1) by norm_num [f,center,lift,start,finish,shift])
    refine ⟨t,?_⟩
    change err (f t) = _
    rw [ht]; norm_num [err,wind,round_eq]
  | inr i =>
    let f := fun t => (γ t).2 i
    have c : Continuous f := (continuous_apply i).comp γ.continuous.snd
    obtain ⟨t,ht⟩ := intermediate_value_univ 1 0 c
      (show (-1/6:ℝ) ∈ Set.Icc (f 1) (f 0) by norm_num [f,center,lift,start,finish,shift])
    refine ⟨t,?_⟩
    change err (f t) = _
    rw [ht]; norm_num [err,wind,round_eq]

def nbr (P : Coupling (Sites n)) (o : Sites n) := univ.filter (fun j => P.w o j ≠ 0)
def sink (P : Coupling (Sites n)) (h : Sites n → ℝ) (o : Sites n) :=
  ∑ j ∈ nbr P o, max 0 (-force P h j)

omit [NeZero n] in
theorem tradeoff (P : Coupling (Sites n)) (o : Sites n) {h : Sites n → ℝ}
    (pos : ∀ i, 0 ≤ h i) (hit : h o = 1/2) :
    (max 0 (1/2-sink P h o))^2 ≤ 4*(nbr P o).card*(energy h-1/4) := by
  have total : ∑ j ∈ nbr P o, P.w o j = 1 := by
    rw [← P.total o]
    apply sum_subset (filter_subset _ _)
    intro j _ ne
    simpa [nbr] using ne
  have row (j : Sites n) (_ : j ∈ nbr P o) :
      P.w o j * (1/2) ≤ 2*h j + max 0 (-force P h j) := by
    have g := single_le_sum (f:=fun k => P.w j k*h k)
      (fun k _ => mul_nonneg (P.nonneg j k) (pos k)) (mem_univ o)
    rw [hit,P.symm j o] at g
    have l := le_max_right (0:ℝ) (-force P h j)
    unfold force at *
    linarith
  have sumrow := sum_le_sum row
  rw [← sum_mul,total,sum_add_distrib,← mul_sum] at sumrow
  have bd : max 0 (1/2-sink P h o) ≤ 2*∑ j ∈ nbr P o, h j := by
    unfold sink
    exact max_le (mul_nonneg (by norm_num) (sum_nonneg (fun j _ => pos j))) (by linarith)
  have sub : nbr P o ⊆ univ.erase o := by
    intro j hj
    have ne := (mem_filter.mp hj).2
    exact mem_erase.mpr ⟨by intro e; subst j; exact ne (P.diag o),mem_univ _⟩
  have pow : ∑ j ∈ nbr P o, h j ^ 2 ≤ energy h - 1/4 := by
    unfold energy
    rw [← sum_erase_add univ _ (mem_univ o),hit]
    have t := sum_le_sum_of_subset_of_nonneg (f:=fun i => h i ^ 2) sub
      (fun i _ _ => sq_nonneg _)
    linarith
  have cs := sum_mul_sq_le_sq_mul_sq (nbr P o) (fun _ => (1:ℝ)) h
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at cs
  linarith only [pow_le_pow_left₀ (le_max_left _ _) bd 2,cs,
    mul_le_mul_of_nonneg_left pow (Nat.cast_nonneg (α:=ℝ) (nbr P o).card)]

omit [NeZero n] in
theorem price_at_every_site (γ : Path (center (start n)) (center (finish n)))
    (o : Sites n) : ∃ t, ∀ P : Coupling (Sites n),
    (max 0 (1/2-sink P (signal (γ t)) o))^2 ≤
      4*(nbr P o).card*(error (γ t)-1/4) := by
  obtain ⟨t,ht⟩ := crossing γ o
  refine ⟨t,fun P => ?_⟩
  rw [← read_energy]
  exact tradeoff P o (fun j => by cases j <;> exact abs_nonneg _) ht

omit [NeZero n] in
theorem degree_floor (γ : Path (center (start n)) (center (finish n)))
    (o : Sites n) : ∃ t, ∀ P : Coupling (Sites n),
    (∀ j, 0 ≤ force P (signal (γ t)) j) →
    1 ≤ 16*(nbr P o).card*(error (γ t)-1/4) := by
  obtain ⟨t,ht⟩ := price_at_every_site γ o
  refine ⟨t,?_⟩
  intro P pos
  have z : sink P (signal (γ t)) o = 0 := by
    apply sum_eq_zero
    intro j _
    exact max_eq_left (neg_nonpos.mpr (pos j))
  have h := ht P
  rw [z,sub_zero,max_eq_right (by norm_num : (0:ℝ) ≤ 1/2)] at h
  linarith

theorem dense_required (γ : Path (center (start n)) (center (finish n)))
    (precise : ∀ t, error (γ t) ≤ cap n) (o : Sites n) :
    ∃ t, ∀ P : Coupling (Sites n), (∀ j, 0 ≤ force P (signal (γ t)) j) →
      n < 2*(nbr P o).card := by
  obtain ⟨t,ht⟩ := degree_floor γ o
  refine ⟨t,?_⟩
  intro P pos
  let d := (nbr P o).card
  have h : 1 ≤ 16*(d:ℝ)*(cap n-1/4) :=
    (ht P pos).trans (mul_le_mul_of_nonneg_left (sub_le_sub_right (precise t) _) (by positivity))
  have np : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  unfold cap δ at h
  rw [add_sub_cancel_left] at h
  field_simp at h
  have q : (n:ℝ) < 2*d := by
    by_contra! l
    have a := mul_le_mul_of_nonneg_right l np.le
    have b : (0:ℝ) ≤ d := Nat.cast_nonneg _
    nlinarith
  exact_mod_cast q

theorem ring_exclusion (hn : 4 ≤ n)
    (γ : Path (center (start n)) (center (finish n)))
    (precise : ∀ t, error (γ t) ≤ cap n) (o : Sites n) :
    ∃ t, ∀ P : Coupling (Sites n), (nbr P o).card ≤ 2 →
      ∃ j, force P (signal (γ t)) j < 0 := by
  obtain ⟨t,ht⟩ := dense_required γ precise o
  refine ⟨t,?_⟩
  intro P sparse
  by_contra! pos
  have := ht P pos
  omega
end
end DeepThought.SlipLocal
