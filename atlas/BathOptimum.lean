import SyncBath
namespace DeepThought.BathOptimum
open Finset Real SyncBudget SyncBath
open scoped Classical
noncomputable section

def price (k A : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => A / (k-1)
  | d+1, x => (min A (k*x) + price k A d (k*x)) / k

variable {k A : ℝ} (hk : 1 < k)

include hk in
theorem positive (d : ℕ) (ha : 0 ≤ A) (x : ℝ) (hx : 0 ≤ x) : 0 ≤ price k A d x := by
  have p : 0 < k := by linarith
  induction d generalizing x with
  | zero => exact div_nonneg ha (by linarith)
  | succ d ih =>
    rw [price]
    have y := mul_nonneg p.le hx
    exact div_nonneg (add_nonneg (le_min ha y) (ih _ y)) p.le

include hk in
theorem mono (A : ℝ) (d : ℕ) : Monotone (price k A d) := by
  have p : 0 < k := by linarith
  induction d with
  | zero => exact fun _ _ _ => le_rfl
  | succ d ih =>
    intro x y h
    rw [price,price]
    have t := mul_le_mul_of_nonneg_left h p.le
    exact div_le_div_of_nonneg_right (add_le_add (min_le_min le_rfl t) (ih t)) p.le

include hk in
theorem decreases (A : ℝ) (d : ℕ) (x : ℝ) : price k A (d+1) x ≤ price k A d x := by
  have p : 0 < k := by linarith
  induction d generalizing x with
  | zero =>
    simp only [price,div_le_iff₀ p]
    have z := div_mul_cancel₀ A (show k-1 ≠ 0 by linarith)
    nlinarith [min_le_left A (k*x)]
  | succ d ih =>
    change (min A (k*x) + price k A (d+1) (k*x)) / k ≤ (min A (k*x) + price k A d (k*x)) / k
    exact div_le_div_of_nonneg_right (add_le_add le_rfl (ih _)) p.le

include hk in
theorem edge (d : ℕ) {x y : ℝ} (top : x ≤ A) (cap : x ≤ k*y) :
    x + price k A d x ≤ k * price k A d y := by
  have p : 0 < k := by linarith
  have z := mul_le_mul_of_nonneg_left (decreases hk A d y) p.le
  rw [price,mul_div_cancel₀ _ p.ne'] at z
  exact (add_le_add (le_min top cap) (mono hk A d cap)).trans z

include hk in
theorem limit (d : ℕ) (r x : ℝ) (range : A ≤ k^d*r*x) :
    price k A d x ≤ (d + r/(k-1) : ℝ)*x := by
  have p : 0 < k := by linarith
  induction d generalizing x with
  | zero =>
    simp only [price,Nat.cast_zero,zero_add,← mul_div_right_comm]
    apply div_le_div_of_nonneg_right _ (by linarith)
    simpa using range
  | succ d ih =>
    rw [price,div_le_iff₀ p,Nat.cast_succ]
    have z := ih (k*x) (by rw [pow_succ] at range; convert range using 1; ring)
    nlinarith [min_le_right A (k*x)]

variable {M B : Type} [Fintype B] {w L K : ℕ} {sig : ℕ → ℕ}
  (R : Reader M w L K sig) (i : Fin L) (P : Equiv.Perm (M × B)) (blank : M)

theorem optimum (hw : 0 < w) (s : Finset (Fin K × B))
    (ok : ∀ x ∈ s, (post R i P x).1 = blank)
    (g : B → ℝ) (one : ∑ b, g b = 1) (pos : ∀ b, 0 ≤ g b)
    (big : 1 < (K : ℝ)) (d : ℕ) (r : ℝ) (ha : 0 ≤ A)
    (bounds : ∀ b, g b ≤ A ∧ A ≤ (K:ℝ)^d*r*g b)
    (cap : ∀ x ∈ s, g x.2 ≤ K * g (post R i P x).2) :
    (K - mass g s) * (1 + d + r/(K-1) : ℝ) ≥ K := by
  let f (b : B) := price K A d (g b)
  let c : ℝ := d + r/(K-1)
  have u : (∑ x ∈ s, (g x.2 + f x.2)) ≤ K * ∑ b, f b := by
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (weighted R i P blank hw s ok f (fun b => positive big d ha _ (pos b))) (by positivity))
    rw [mul_sum]
    exact sum_le_sum fun x hx => edge big d (bounds x.2).1 (cap x hx)
  have v : (∑ x ∈ s, (c*g x.2 - f x.2)) ≤ ∑ x : Fin K × B, (c*g x.2 - f x.2) :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun x _ _ => sub_nonneg.mpr (limit big d r _ (bounds x.2).2))
  rw [Fintype.sum_prod_type] at v
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_sub_distrib,← mul_sum,one,mul_one] at v
  rw [sum_add_distrib] at u
  unfold mass
  unfold c at v
  linarith
end
end DeepThought.BathOptimum
