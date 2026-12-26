import Mathlib
namespace DeepThought.BalancedRuns

-- At each junction a reversal merges exactly one pair of adjacent writes.
def turns : List Bool → ℕ
  | [] => 0
  | [_] => 0
  | x :: y :: xs => (if x = y then 0 else 1) + turns (y :: xs)

def weight : List Bool → ℕ
  | [] => 1
  | [_] => 1
  | x :: y :: xs => (if x = y then 2 else 1) * weight (y :: xs)

theorem uniform (xs : List Bool) :
    weight xs * 2^(turns xs) = 2^(xs.length-1) := by
  induction xs using turns.induct with
  | case1 => rfl
  | case2 x => rfl
  | case3 x y xs ih =>
    rw [weight, turns, pow_add]
    simp only [List.length_cons, Nat.add_sub_cancel] at ih ⊢
    split_ifs <;> simp only [pow_zero,pow_one,one_mul] <;>
      rw [pow_succ] <;> nlinarith

-- A layer has two interior choices of successor in the weighted tree,
-- with weights two and one. Sum over words with a fixed first sign.
theorem mass (n : ℕ) :
    (∑ f : Fin n → Bool, ∏ i, (if f i then (1:ℕ) else 2)) = 3^n := by
  rw [← Fintype.prod_sum (fun (_ : Fin n) (b : Bool) => if b then (1:ℕ) else 2)]
  simp [Fintype.sum_bool]

noncomputable section

-- For independent direction choices, deviation from a fair coin loses more
-- entropy than it can gain in reduced boundary collisions.
theorem bias (a b : ℝ) :
    2*a*b ≤ a^2+b^2 := by nlinarith [sq_nonneg (a-b)]

theorem cost (p q : ℝ) :
    p*(1-q)+(1-p)*q = 1/2 - 2*(p-1/2)*(q-1/2) := by ring

theorem optimum (p : ℝ) (ha : 0 < p) (hb : p < 1) :
    p * Real.log ((1/3)/p) + (1-p)*Real.log ((2/3)/(1-p)) ≤ 0 := by
  have x := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (show 0 < (1/3)/p by positivity)) ha.le
  have h : 0 < 1-p := by linarith
  have y := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (show 0 < (2/3)/(1-p) by positivity)) h.le
  rw [mul_sub, mul_div_cancel₀ _ ha.ne'] at x
  rw [mul_sub, mul_div_cancel₀ _ h.ne'] at y
  linarith
end
end DeepThought.BalancedRuns
