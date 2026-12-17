import Mathlib.Tactic.Ring

namespace DeepThought.SquareCoverParity

/-- Count completions of a partial observation with the requested XOR.
A missing coordinate permits either bit. -/
def count : List (Option Bool) → Bool → ℕ
  | [], b => if b then 0 else 1
  | some false :: xs, b => count xs b
  | some true :: xs, b => count xs (!b)
  | none :: xs, b => count xs b + count xs (!b)

theorem proper (xs : List (Option Bool)) (h : none ∈ xs) :
    count xs false = count xs true := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    cases x with
    | none => simp [count, Nat.add_comm]
    | some v =>
      have eq := ih (by simpa using h)
      cases v <;> simp [count, eq]

theorem size (n : ℕ) (b : Bool) :
    count (List.replicate (n+1) none) b = 2^n := by
  induction n generalizing b with
  | zero => cases b <;> rfl
  | succ n ih =>
    rw [List.replicate_succ, count, ih, ih, pow_succ]
    ring

theorem silence (n : ℕ) (b : Bool) :
    count (List.replicate n (some false)) b = if b then 0 else 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, count, ih]

end DeepThought.SquareCoverParity
