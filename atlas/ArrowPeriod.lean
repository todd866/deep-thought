import Mathlib
namespace DeepThought.ArrowPeriod

def mark := [true,false,true,true,true,false,false,false,true,false]
def word (b : Bool) := if b then false :: true :: mark else false :: mark
def encode (xs : List Bool) := xs.flatMap word

theorem reserve (xs : List Bool) : 11 * xs.length ≤ (encode xs).length := by
  induction xs with
  | nil => simp
  | cons b xs ih =>
    have h : 11 ≤ (word b).length := by cases b <;> decide
    change 11 * (b :: xs).length ≤ (word b ++ encode xs).length
    rw [List.length_cons, List.length_append]
    omega

theorem sameTwo (b : Bool) (v : List Bool) :
    (word b ++ v).take 2 = [false,true] := by cases b <;> rfl

theorem splitThree (b : Bool) (v : List Bool) :
    (word b ++ v).take 3 = [false,true,b] := by cases b <;> rfl

theorem agreement (u xs v w : List Bool) (a b : Bool) (n : ℕ)
    (h : n ≤ u.length + 11 * xs.length + 2) :
    ((u ++ encode xs) ++ (word a ++ v)).take n =
    ((u ++ encode xs) ++ (word b ++ w)).take n := by
  have bound : n - (u ++ encode xs).length ≤ 2 := by
    rw [List.length_append]
    have := reserve xs
    omega
  conv_lhs => rw [List.take_append]
  conv_rhs => rw [List.take_append]
  have eq := congrArg (List.take (n - (u ++ encode xs).length))
    ((sameTwo a v).trans (sameTwo b w).symm)
  rw [List.take_take, List.take_take, min_eq_left bound] at eq
  rw [eq]

theorem horizon (k : ℕ) (hk : 1 ≤ k) (d : ℕ) (hd : 11 ≤ d) :
    11*k+2 ≤ d + 11*(k-1)+2 := by omega

theorem periodDivides (p c k : ℕ) (hp : 0 < p)
    (h : (c : ℚ) / p = 1 / (23 * 2^k : ℚ)) : 23 * 2^k ∣ p := by
  have e := (div_eq_div_iff (by positivity : (p : ℚ) ≠ 0)
    (by positivity : (23 * 2^k : ℚ) ≠ 0)).mp h
  rw [one_mul, mul_comm] at e
  exact ⟨c, by exact_mod_cast e.symm⟩
end DeepThought.ArrowPeriod
