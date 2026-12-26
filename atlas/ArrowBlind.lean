import Mathlib
namespace DeepThought.ArrowBlind

-- Two equally likely continuations suffice through lag eleven.
def position (i t restart : ℕ) :=
  if t < i then i - t else restart - (t - i)

def hits (i j : ℕ) :=
  (if i = j then 1 else 0) +
    ((List.range 11).map fun t =>
      (if position i (t+1) 11 = j then 1 else 0) +
      (if position i (t+1) 12 = j then 1 else 0)).sum

set_option maxHeartbeats 4000000 in
theorem occupancy : ∀ i j : Fin 12,
    hits (i.val+1) (j.val+1) = if j.val = 11 then 1 else 2 := by
  decide

theorem budget (n t : ℕ) (hn : 2 ≤ n) (ht : t ≤ 11) :
    0 < n - 1 + t ∧ n - 1 + t ≤ n + 10 := by omega

theorem closePath (w : ℕ → ℚ) (j : Fin 12) (i : Fin 12)
    (h : (hits (i.val+1) (j.val+1) : ℚ) =
      w 0 + 2 * ∑ t ∈ Finset.range 11, w (t+1)) (q : ℚ) :
    q * w 0 / 23 + ∑ t ∈ Finset.range 11, 2 * q * w (t+1) / 23 =
      q * (if j.val = 11 then 1 else 2) / 23 := by
  rw [occupancy] at h
  push_cast at h
  rw [← Finset.sum_div, ← Finset.mul_sum, ← add_div, ← h.symm]
  ring

theorem blind (a : Finset ℕ) (weights errors : ℕ → ℚ)
    (hw : ∀ i ∈ a, 0 ≤ weights i) (hs : ∑ i ∈ a, weights i = 1)
    (mean : ∑ i ∈ a, weights i * errors i = 0) :
    ∃ i ∈ a, errors i ≤ 0 := by
  by_contra! h
  have ex : ∃ i ∈ a, 0 < weights i := by
    by_contra! hn
    have hle : ∑ i ∈ a, weights i ≤ 0 := Finset.sum_nonpos hn
    linarith
  obtain ⟨i, hi, hp⟩ := ex
  have := Finset.sum_pos' (f := fun i => weights i * errors i)
    (fun j hj => mul_nonneg (hw j hj) (h j hj).le)
    ⟨i, hi, mul_pos hp (h i hi)⟩
  linarith
end DeepThought.ArrowBlind
