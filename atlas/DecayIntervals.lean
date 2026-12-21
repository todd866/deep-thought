import Mathlib
namespace DeepThought.DecayIntervals
open Finset
noncomputable section

def alt (k : ℕ) : ℤ := (-1)^k

theorem sign (k : ℕ) : alt k = 1 ∨ alt k = -1 := by
  induction k with
  | zero => left; rfl
  | succ k ih =>
    have z : alt (k+1) = -alt k := by simp [alt,pow_succ]
    omega

theorem parity (s : ℕ → ℤ) (h : ∀ i, s i = 1 ∨ s i = -1) (l n : ℕ) :
    (∑ i ∈ range n, s (l+i)) % 2 = (n:ℤ) % 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have j := h (l+n)
    omega

theorem telescope (l n : ℕ) :
    2 * (∑ i ∈ range n, alt (l+i)) = alt l - alt (l+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,mul_add,ih]
    have z : alt (l+(n+1)) = -alt (l+n) := by rw [← add_assoc]; simp [alt,pow_succ]
    linarith

theorem optimal (s : ℕ → ℤ) (h : ∀ i, s i = 1 ∨ s i = -1) (l n : ℕ) :
    (∑ i ∈ range n, alt (l+i))^2 ≤ (∑ i ∈ range n, s (l+i))^2 := by
  have t := telescope l n
  have a := sign l
  have b := sign (l+n)
  have c := parity s h l n
  have d := parity alt sign l n
  have k : |∑ i ∈ range n, alt (l+i)| ≤ |∑ i ∈ range n, s (l+i)| := by
    rw [abs_le]
    have z := le_abs_self (∑ i ∈ range n, s (l+i))
    have y := neg_le_abs (∑ i ∈ range n, s (l+i))
    omega
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) k 2

def energy (N : ℕ) (w : ℕ → ℕ → ℝ) (s : ℕ → ℤ) :=
  ∑ l ∈ range N, ∑ k ∈ range (N-l), w l k * ((∑ i ∈ range (k+1), s (l+i) : ℤ) : ℝ)^2

theorem minimum (N : ℕ) (w : ℕ → ℕ → ℝ) (p : ∀ l k, 0 ≤ w l k)
    (s : ℕ → ℤ) (h : ∀ i, s i = 1 ∨ s i = -1) :
    energy N w alt ≤ energy N w s := by
  apply sum_le_sum
  intro l _
  apply sum_le_sum
  intro k _
  apply mul_le_mul_of_nonneg_left _ (p l k)
  exact_mod_cast optimal s h l (k+1)

theorem mixed (u v d : ℝ) (p : 0 ≤ d) (l r : ℝ) (a : l ≤ u) (b : r ≤ v) :
    0 ≤ d*u*v - d*l*v - d*u*r + d*l*r := by
  have h := mul_nonneg (mul_nonneg p (sub_nonneg.mpr a)) (sub_nonneg.mpr b)
  linarith

theorem growing (b d x y : ℝ) (p : 0 < b) (diag : 2*b < d) (t : 0 < x) (l : y < x) :
    x < (d*x-b*y)/b := by
  rw [lt_div_iff₀ p]
  nlinarith

end
end DeepThought.DecayIntervals
