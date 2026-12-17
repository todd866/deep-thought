import ObserverMemory

namespace DeepThought.ObserverOrder

-- Two pieces of a cyclic interval remaining after a nontrivial shift.
def overlap (n k h : ℕ) := (k-h) + (k+h-n)

theorem peak (n k h : ℕ) (lower : 2 ≤ k) (upper : k+2 ≤ n)
    (pos : 1 ≤ h) (small : h < n) :
    overlap n k h = k-1 ↔ h = 1 ∨ h = n-1 := by
  unfold overlap
  omega

theorem others (n k h : ℕ) (lower : 2 ≤ k) (upper : k+2 ≤ n)
    (pos : 2 ≤ h) (small : h+2 ≤ n) : overlap n k h ≤ k-2 := by
  unfold overlap
  omega

-- In 29 slots, 14 stride classes are available. Translation by the
-- random starting point cancels from the comparison.
theorem translate (r j d : ℕ) :
    (r + (j+1)*d) % 29 = ((r+j*d) % 29 + d) % 29 := by
  rw [Nat.succ_mul, ← Nat.add_assoc, Nat.mod_add_mod]

theorem distinct : ∀ i j : Fin 14,
    (i.val+1 = j.val+1 ∨ i.val+1 = 29-(j.val+1)) → i = j := by
  intro i j h
  exact Fin.ext (by omega)

theorem interior (p : ℝ) (lo : 1/12 ≤ p) (hi : p ≤ 11/12)
    (k : ℕ) (lower : 29*p-1 < k) (upper : (k:ℝ) < 29*p+1) :
    2 ≤ k ∧ k+2 ≤ 29 := by
  have a : (1:ℝ) < k := by linarith
  have b : (k:ℝ) < 28 := by linarith
  have c : 1 < k := by exact_mod_cast a
  have d : k < 28 := by exact_mod_cast b
  omega

end DeepThought.ObserverOrder
