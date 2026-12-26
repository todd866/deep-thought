import Mathlib
namespace DeepThought.PhaseRun
open Finset
noncomputable section

variable {S Z : Type*} [Fintype S]

def emit (K : S → Z → S → ℝ) (s : S) (z : Z) := ∑ t, K s z t

def path (K : S → Z → S → ℝ) (s : S) : List Z → ℝ
  | [] => 1
  | z :: zs => ∑ t, K s z t * path K t zs

theorem pathBound (K : S → Z → S → ℝ) (hK : ∀ s z t, 0 ≤ K s z t)
    (v : Z → ℝ) (hv : ∀ z, 0 ≤ v z) (cap : ∀ s z, emit K s z ≤ v z)
    (s : S) (zs : List Z) : path K s zs ≤ (zs.map v).prod := by
  induction zs generalizing s with
  | nil => simp [path]
  | cons z zs ih =>
    rw [path, List.map_cons, List.prod_cons]
    have p : 0 ≤ (zs.map v).prod := by
      apply List.prod_nonneg
      simp [hv]
    calc
      _ ≤ ∑ t, K s z t * (zs.map v).prod :=
        sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (ih t) (hK s z t)
      _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (cap s z) p

theorem firstFree [Fintype Z] (K : S → Z → S → ℝ)
    (hK : ∀ s z t, 0 ≤ K s z t) (norm : ∀ s, ∑ z, emit K s z = 1)
    (v : Z → ℝ) (hv : ∀ z, 0 ≤ v z) (cap : ∀ s z, emit K s z ≤ v z)
    (s : S) (tail : Z → List Z) (p : ℝ)
    (hp : ∀ z, ((tail z).map v).prod ≤ p) :
    ∑ z, path K s (z :: tail z) ≤ p := by
  calc
    _ ≤ ∑ z, emit K s z * p := by
      apply sum_le_sum
      intro z _
      rw [path, emit, sum_mul]
      exact sum_le_sum fun t _ => mul_le_mul_of_nonneg_left
        ((pathBound K hK v hv cap t _).trans (hp z)) (hK s z t)
    _ = p := by rw [← sum_mul, norm, one_mul]

theorem groupBound (A : Finset Z) (v : Z → ℝ) (hv : ∀ z, 0 ≤ v z)
    (sum : ∑ z ∈ A, v z ≤ 1) :
    (A.card : ℝ)^A.card * ∏ z ∈ A, v z ≤ 1 := by
  rw [← prod_const, ← prod_mul_distrib]
  by_cases h : ∃ z ∈ A, (A.card:ℝ) * v z = 0
  · obtain ⟨z,hz,he⟩ := h
    rw [prod_eq_zero hz he]
    norm_num
  push Not at h
  have pos (z) (hz : z ∈ A) : 0 < (A.card:ℝ) * v z :=
    lt_of_le_of_ne (mul_nonneg (by positivity) (hv z)) (h z hz).symm
  apply (Real.log_le_log_iff (prod_pos pos) (by norm_num : (0:ℝ) < 1)).mp
  rw [Real.log_prod h, Real.log_one]
  refine (sum_le_sum fun z hz => Real.log_le_sub_one_of_pos (pos z hz)).trans ?_
  rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_left sum (Nat.cast_nonneg (α := ℝ) A.card)]

theorem penalty (m : ℕ) : 4^(m-1) ≤ m^m := by
  induction m with
  | zero => decide
  | succ m ih =>
    by_cases h : m < 3
    · interval_cases m <;> decide
    have e : m+1-1 = (m-1)+1 := by omega
    rw [e, pow_succ, pow_succ]
    exact Nat.mul_le_mul (ih.trans (Nat.pow_le_pow_left (by omega) m)) (by omega)

theorem rotationProduct (v : Z → ℝ) (a b : List Z) :
    ((a++b).map v).prod = ((b++a).map v).prod := by
  simp [mul_comm]

theorem repeatProduct (v : Z → ℝ) (a : List Z) (n : ℕ) :
    (((List.replicate n a).flatten).map v).prod = (a.map v).prod^n := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, pow_succ, mul_comm]
theorem phasePenalty [Fintype Z] (K : S → Z → S → ℝ)
    (hK : ∀ s z t, 0 ≤ K s z t) (norm : ∀ s, ∑ z, emit K s z = 1)
    (f : Z → S) :
    (4:ℝ)^Fintype.card Z * (∏ z, emit K (f z) z) ≤ 4^Fintype.card S := by
  classical
  let v := fun z => emit K (f z) z
  have hv : ∀ z, 0 ≤ v z := fun z => sum_nonneg fun t _ => hK _ _ _
  have localBound (s : S) :
      (∏ z ∈ univ.filter (fun z => f z = s), (4:ℝ) * v z) ≤ 4 := by
    let A := univ.filter (fun z => f z = s)
    have mass : ∑ z ∈ A, v z ≤ 1 := by
      calc
        _ = ∑ z ∈ A, emit K s z := sum_congr rfl fun z hz => by
          simp [v, (mem_filter.mp hz).2]
        _ ≤ ∑ z, emit K s z := sum_le_sum_of_subset_of_nonneg (subset_univ A)
          fun z _ _ => sum_nonneg fun t _ => hK _ _ _
        _ = 1 := norm s
    have h : (4:ℝ)^A.card ≤ 4 * (A.card:ℝ)^A.card := by
      have hp : (4:ℝ)^(A.card-1) ≤ (A.card:ℝ)^A.card := by exact_mod_cast penalty A.card
      calc
        _ ≤ (4:ℝ)^(A.card-1+1) := pow_le_pow_right₀ (by norm_num) (by omega)
        _ ≤ _ := by rw [pow_succ, mul_comm]; gcongr
    rw [prod_mul_distrib, prod_const]
    exact (mul_le_mul_of_nonneg_right h (prod_nonneg fun z _ => hv z)).trans
      (by rw [mul_assoc]; exact mul_le_of_le_one_right (by norm_num) (groupBound A v hv mass))
  have allBound (B : Finset S) :
      (∏ s ∈ B, ∏ z ∈ univ.filter (fun z => f z = s), (4:ℝ) * v z) ≤ ∏ _s ∈ B, (4:ℝ) := by
    induction B using Finset.induction_on with
    | empty => simp
    | @insert s B hs ih =>
      rw [prod_insert hs, prod_insert hs]
      exact mul_le_mul (localBound s) ih
        (prod_nonneg fun _ _ => prod_nonneg fun z _ => mul_nonneg (by norm_num) (hv z))
        (by norm_num)
  have b := allBound univ
  rw [prod_fiberwise univ f (fun z => (4:ℝ) * v z), prod_mul_distrib] at b
  simp only [prod_const, card_univ] at b
  exact b

end
end DeepThought.PhaseRun
