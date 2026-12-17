import QuantileRecord

namespace DeepThought.HiddenJoint
open Finset
noncomputable section
variable {d : ℕ}

def toggle (i : Fin d) (x : Fin d → Bool) (j : Fin d) :=
  if j = i then !(x j) else x j

def parity (x : Fin d → Bool) : ℝ := ∏ j, if x j then (-1 : ℝ) else 1

theorem twice (i : Fin d) (x : Fin d → Bool) : toggle i (toggle i x) = x := by
  funext j
  by_cases h : j = i <;> simp [toggle, h]

theorem reversed (i : Fin d) (x : Fin d → Bool) : parity (toggle i x) = -parity x := by
  let s (y : Fin d → Bool) (j : Fin d) : ℝ := if y j then -1 else 1
  have e : ∏ j ∈ univ.erase i, s (toggle i x) j = ∏ j ∈ univ.erase i, s x j := by
    apply prod_congr rfl
    intro j hj
    simp [s, toggle, (mem_erase.mp hj).1]
  change (∏ j, s (toggle i x) j) = -(∏ j, s x j)
  rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase univ (s x) (mem_univ i), e]
  have a : s (toggle i x) i = -s x i := by cases h : x i <;> simp [s, toggle, h]
  rw [a, neg_mul]

/-- Every statistic ignoring one coordinate has zero parity contrast. -/
theorem invisible (i : Fin d) (f : (Fin d → Bool) → ℝ)
    (blind : ∀ x, f (toggle i x) = f x) :
    ∑ x, parity x * f x = 0 := by
  let e : Equiv.Perm (Fin d → Bool) := ⟨toggle i, toggle i, twice i, twice i⟩
  have h := Equiv.sum_comp e (fun x => parity x * f x)
  change (∑ x, parity (toggle i x) * f (toggle i x)) = _ at h
  simp_rw [reversed, blind, neg_mul, sum_neg_distrib] at h
  linarith

/-- The full interaction detects the sign at every vertex. -/
theorem visible (x : Fin d → Bool) : parity x * parity x = 1 := by
  unfold parity
  rw [← prod_mul_distrib]
  apply prod_eq_one
  intro j _
  cases x j <;> simp

def weighted (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => b * weighted b n + (n+1)

theorem storage (b : ℕ) (hb : 2 ≤ b) (n : ℕ) :
    weighted b n + (n+2) ≤ 2*b^n := by
  induction n with
  | zero => simp [weighted]
  | succ n ih =>
    rw [weighted, pow_succ]
    nlinarith [Nat.mul_le_mul_left b ih, Nat.mul_le_mul_right (n+2) hb]

def risk : ℕ → ℝ
  | 0 => 1/4
  | n+1 => risk n / 4 + (1/8:ℝ)^(n+1)

theorem distortion (n : ℕ) :
    risk n = 5/4*(1/4:ℝ)^n - (1/8:ℝ)^n := by
  induction n with
  | zero => norm_num [risk]
  | succ n ih =>
    rw [risk, ih, pow_succ, pow_succ]
    ring

end
end DeepThought.HiddenJoint
