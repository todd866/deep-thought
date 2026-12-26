import Mathlib
namespace DeepThought.LockFrame

def balanced (xs : List ℕ) := xs.sum = 2*xs.length
def marker (r : ℕ) := [2] ++ List.replicate r 0 ++ List.replicate (2*r) 3

theorem budget (xs : List ℕ) (h : ∀ x ∈ xs, x ≤ 3) :
    xs.sum + 3 * xs.count 0 ≤ 3*xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    by_cases e : x = 0
    · subst x
      simp
      omega
    · simp [List.count_cons, e]
      omega

theorem safe (xs : List ℕ) (h : ∀ x ∈ xs, x ≤ 3) (b : balanced xs) :
    xs.count 0 < xs.length / 3 + 1 := by
  have := budget xs h
  unfold balanced at b
  omega

theorem markerBalance (r : ℕ) : balanced (marker r) := by
  simp [marker, balanced, List.sum_replicate]
  <;> omega

theorem join (xs ys : List ℕ) (a : balanced xs) (b : balanced ys) :
    balanced (xs ++ ys) := by
  simp only [balanced, List.length_append, List.sum_append] at *
  omega

theorem arrow (r : ℕ) :
    ([2] ++ List.replicate r 0 ++ [3] : List ℕ).reverse ≠
      [2] ++ List.replicate r 0 ++ [3] := by
  simp

theorem overhead (n : ℕ) :
    n*(n+1) + (1 + 3*(n/3+1)) ≤ n*n + 2*n + 4 := by
  rw [Nat.mul_add]
  omega
end DeepThought.LockFrame
