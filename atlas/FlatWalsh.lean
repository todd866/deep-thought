import Mathlib

namespace DeepThought.FlatWalsh
noncomputable section

private def splitEquiv (k : ℕ) : Fin (2 ^ (k + 1)) ≃ Fin 2 × Fin (2 ^ k) :=
  (finCongr (pow_succ' 2 k)).trans finProdFinEquiv.symm

def hadamard2 (a b : Fin 2) : ℝ :=
  (if a = 1 ∧ b = 1 then (-1 : ℝ) else 1) / Real.sqrt 2

theorem hadamard2_sq (a b : Fin 2) : (hadamard2 a b) ^ 2 = 1 / 2 := by
  have hsq : (Real.sqrt 2) ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  fin_cases a <;> fin_cases b <;> simp [hadamard2, div_pow, hsq]

theorem hadamard2_cols (i j : Fin 2) :
    (∑ a : Fin 2, hadamard2 a i * hadamard2 a j) = if i = j then 1 else 0 := by
  have hinv : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  fin_cases i <;> fin_cases j
  · simp [hadamard2, hinv]
  · simp [hadamard2]; ring
  · simp [hadamard2]; ring
  · simp [hadamard2, div_eq_mul_inv, hinv]; norm_num

def double {k : ℕ} (w : Fin (2 ^ k) → Fin (2 ^ k) → ℝ) :
    Fin (2 ^ (k + 1)) → Fin (2 ^ (k + 1)) → ℝ :=
  fun a b =>
    let ea := splitEquiv k a
    let eb := splitEquiv k b
    hadamard2 ea.1 eb.1 * w ea.2 eb.2

theorem double_cols {k : ℕ} {w : Fin (2 ^ k) → Fin (2 ^ k) → ℝ}
    (hw : ∀ i j, (∑ a, w a i * w a j) = if i = j then 1 else 0)
    (i j : Fin (2 ^ (k + 1))) :
    (∑ a, double w a i * double w a j) = if i = j then 1 else 0 := by
  let e := splitEquiv k
  have hsum :
      (∑ a : Fin (2 ^ (k + 1)), double w a i * double w a j) =
        ∑ p : Fin 2 × Fin (2 ^ k),
          (hadamard2 p.1 (e i).1 * hadamard2 p.1 (e j).1) *
            (w p.2 (e i).2 * w p.2 (e j).2) := by
    refine Fintype.sum_equiv e _ _ (fun a => ?_)
    dsimp [double, e]
    ring
  rw [hsum, Fintype.sum_prod_type]
  have hfactor :
      (∑ a₁ : Fin 2, ∑ a₂ : Fin (2 ^ k),
          (hadamard2 a₁ (e i).1 * hadamard2 a₁ (e j).1) *
            (w a₂ (e i).2 * w a₂ (e j).2)) =
        (∑ a₁ : Fin 2, hadamard2 a₁ (e i).1 * hadamard2 a₁ (e j).1) *
          (∑ a₂ : Fin (2 ^ k), w a₂ (e i).2 * w a₂ (e j).2) := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  rw [hfactor, hadamard2_cols, hw]
  by_cases hij : i = j
  · subst hij
    simp
  · have hne : e i ≠ e j := fun h => hij (e.injective h)
    by_cases h1 : (e i).1 = (e j).1
    · have h2 : (e i).2 ≠ (e j).2 := fun h2 => hne (Prod.ext h1 h2)
      simp [hij, h1, h2]
    · simp [hij, h1]

theorem double_sq {k : ℕ} {w : Fin (2 ^ k) → Fin (2 ^ k) → ℝ}
    (hw : ∀ i j, (w i j) ^ 2 = 1 / (2 : ℝ) ^ k)
    (i j : Fin (2 ^ (k + 1))) :
    (double w i j) ^ 2 = 1 / (2 : ℝ) ^ (k + 1) := by
  dsimp [double]
  rw [mul_pow, hadamard2_sq, hw, pow_succ']
  ring

def walsh : (k : ℕ) → Fin (2 ^ k) → Fin (2 ^ k) → ℝ
  | 0 => fun _ _ => 1
  | k + 1 => double (walsh k)

theorem walsh_cols (k : ℕ) :
    ∀ i j, (∑ a, walsh k a i * walsh k a j) = if i = j then 1 else 0 := by
  induction k with
  | zero =>
    intro i j
    have hij : i = j := Fin.ext (by omega)
    subst hij
    simp [walsh]
  | succ k ih =>
    exact double_cols ih

theorem walsh_sq (k : ℕ) :
    ∀ i j, (walsh k i j) ^ 2 = 1 / (2 : ℝ) ^ k := by
  induction k with
  | zero =>
    intro i j
    simp [walsh]
  | succ k ih =>
    exact double_sq ih

theorem existsFlat (k : ℕ) :
    ∃ w : Fin (2 ^ k) → Fin (2 ^ k) → ℝ,
      (∀ i j, (∑ a, w a i * w a j) = if i = j then 1 else 0) ∧
      (∀ i j, (w i j) ^ 2 = 1 / (2 : ℝ) ^ k) :=
  ⟨walsh k, walsh_cols k, walsh_sq k⟩

end
end DeepThought.FlatWalsh
