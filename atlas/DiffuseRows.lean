import Mathlib

namespace DeepThought.DiffuseRows

/-- Two row caps multiply, even for substochastic matrices. -/
theorem twoCaps (n : ℕ) (M : Matrix (Fin (n+2)) (Fin (n+2)) ℝ)
    (pos : ∀ r s, 0 ≤ M r s) (mass : ∀ r, ∑ s, M r s ≤ 1)
    (i j : Fin (n+2)) (hne : i ≠ j) (a b : ℝ)
    (hi : ∀ s, M i s ≤ a) (hj : ∀ s, M j s ≤ b) :
    |M.det| ≤ a*b := by
  have ha := (pos i i).trans (hi i)
  have hb := (pos j j).trans (hj j)
  induction n with
  | zero =>
    have pair (r s : Fin 2) : M i r * M j s ≤ a*b :=
      mul_le_mul (hi r) (hj s) (pos j s) ha
    rw [Matrix.det_fin_two]
    have p := pair 0 1
    have q := pair 1 0
    have u := mul_nonneg (pos 0 0) (pos 1 1)
    have v := mul_nonneg (pos 0 1) (pos 1 0)
    have cases : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by
      revert hne
      fin_cases i <;> fin_cases j <;> decide
    rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    all_goals rw [abs_le]; constructor <;> nlinarith
  | succ n ih =>
    have card : ({i,j} : Finset (Fin (n+1+2))).card < (Finset.univ : Finset (Fin (n+1+2))).card := by
      rw [Finset.card_pair hne, Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨k,_,hk⟩ := Finset.exists_mem_notMem_of_card_lt_card card
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    obtain ⟨u,hu⟩ := Fin.exists_succAbove_eq (Ne.symm hk.1)
    obtain ⟨v,hv⟩ := Fin.exists_succAbove_eq (Ne.symm hk.2)
    have uv : u ≠ v := by rintro rfl; exact hne (hu.symm.trans hv)
    have sub (s : Fin (n+1+2)) :
        |(M.submatrix k.succAbove s.succAbove).det| ≤ a*b := by
      refine ih (M.submatrix k.succAbove s.succAbove) (fun r c => pos (k.succAbove r) (s.succAbove c)) ?_ u v uv ?_ ?_
      · intro t
        have h := mass (k.succAbove t)
        rw [Fin.sum_univ_succAbove _ s] at h
        simp only [Matrix.submatrix_apply]
        linarith [pos (k.succAbove t) s]
      · intro t; simpa only [Matrix.submatrix_apply, hu] using hi (s.succAbove t)
      · intro t; simpa only [Matrix.submatrix_apply, hv] using hj (s.succAbove t)
    rw [Matrix.det_succ_row M k]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ s, M k s * (a*b) := by
        apply Finset.sum_le_sum
        intro s _
        rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_nonneg (pos k s)]
        exact mul_le_mul_of_nonneg_left (sub s) (pos k s)
      _ ≤ a*b := by
        rw [← Finset.sum_mul]
        exact mul_le_of_le_one_left (mul_nonneg ha hb) (mass k)

theorem quarter (n : ℕ) (M : Matrix (Fin (n+2)) (Fin (n+2)) ℝ)
    (pos : ∀ r s, 0 ≤ M r s) (mass : ∀ r, ∑ s, M r s = 1)
    (i j : Fin (n+2)) (hne : i ≠ j)
    (hi : ∀ s, M i s ≤ 1/2) (hj : ∀ s, M j s ≤ 1/2) :
    |M.det| ≤ 1/4 := by
  linarith [twoCaps n M pos (fun r => (mass r).le) i j hne _ _ hi hj]

theorem forcedMajority (n : ℕ) (M : Matrix (Fin (n+2)) (Fin (n+2)) ℝ)
    (pos : ∀ r s, 0 ≤ M r s) (mass : ∀ r, ∑ s, M r s ≤ 1)
    (i j : Fin (n+2)) (hne : i ≠ j) (hi : ∀ s, M i s ≤ 1/2)
    (big : 1/4 < |M.det|) : ∃ k, 1/2 < M j k ∧ 2*|M.det| ≤ M j k := by
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image Finset.univ (M j) Finset.univ_nonempty
  have h := twoCaps n M pos mass i j hne (1/2) (M j k) hi (fun s => hk s (Finset.mem_univ s))
  exact ⟨k, by constructor <;> linarith⟩

/-- Subtract the excess over a midpoint. The residual row has cap 1-p. -/
theorem straighten (n : ℕ) (M : Matrix (Fin (n+2)) (Fin (n+2)) ℝ)
    (pos : ∀ r s, 0 ≤ M r s) (mass : ∀ r, ∑ s, M r s ≤ 1)
    (i j k : Fin (n+2)) (hne : i ≠ j) (hi : ∀ s, M i s ≤ 1/2)
    (maj : 1/2 < M j k) (σ : ℝ) (sign : |σ| = 1)
    (big : 1/4 < σ*M.det) :
    1/4 < σ*(M.updateRow j (Pi.single k 1)).det := by
  let e : Fin (n+2) → ℝ := Pi.single k 1
  let t := 2*M j k - 1
  let v := M j - t • e
  have ht : 0 < t := by unfold t; linarith
  have single (s) : M j s ≤ 1 :=
    (Finset.single_le_sum (f := M j) (fun l _ => pos j l)
      (Finset.mem_univ s)).trans (mass j)
  have bounds (s) : 0 ≤ v s ∧ v s ≤ M j s ∧ v s ≤ 1-M j k := by
    by_cases h : s = k
    · subst s
      simp only [v,t,e,Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul]
      constructor <;> [skip; constructor] <;> linarith [single k]
    · have pair : M j s ≤ ∑ l ∈ Finset.univ.erase k, M j l :=
        Finset.single_le_sum (f := M j) (fun l _ => pos j l)
          (Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩)
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ k)] at pair
      simp [v,e,Pi.single_eq_of_ne h]
      exact ⟨pos j s, by linarith [mass j]⟩
  have le (r s) : 0 ≤ M.updateRow j v r s ∧ M.updateRow j v r s ≤ M r s := by
    by_cases h : r = j
    · subst r
      rw [Matrix.updateRow_self]
      exact ⟨(bounds s).1, (bounds s).2.1⟩
    rw [Matrix.updateRow_ne h]
    exact ⟨pos r s, le_rfl⟩
  have bound := twoCaps n (M.updateRow j v) (fun r s => (le r s).1)
    (fun r => (Finset.sum_le_sum (fun s _ => (le r s).2)).trans (mass r))
    i j hne (1/2) (1-M j k) (fun s => (le i s).2.trans (hi s))
    (by intro s; rw [Matrix.updateRow_self]; exact (bounds s).2.2)
  have upper := le_abs_self (σ*(M.updateRow j v).det)
  rw [abs_mul, sign, one_mul] at upper
  have eq : M.det = t*(M.updateRow j e).det + (M.updateRow j v).det := by
    rw [← Matrix.det_updateRow_smul, ← Matrix.det_updateRow_add,
      show t • e + v = M j by unfold v; abel, Matrix.updateRow_eq_self]
  change 1/4 < σ*(M.updateRow j e).det
  apply lt_of_mul_lt_mul_left _ ht.le
  rw [eq] at big
  unfold t at *
  linarith

/-- Route missing mass into a single absorbing state. -/
noncomputable def complete {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) ℝ :=
  Matrix.fromBlocks M (Matrix.of fun i _ => 1 - ∑ j, M i j) 0 1

theorem absorbing {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (pos : ∀ r s, 0 ≤ M r s) (mass : ∀ r, ∑ s, M r s ≤ 1) :
    (complete M).det = M.det ∧ (∀ i j, 0 ≤ complete M i j) ∧
    ∀ i, ∑ j, complete M i j = 1 := by
  refine ⟨by simp [complete], ?_, ?_⟩
  · intro i j
    cases i <;> cases j <;> simp [complete, pos, sub_nonneg.mpr, mass]
  · intro i
    rw [Fintype.sum_sum_type]
    cases i <;> simp [complete]

end DeepThought.DiffuseRows
