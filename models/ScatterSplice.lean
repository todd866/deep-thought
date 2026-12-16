import ScatterShell

/-! Split a scalar sequence at N in the product topology. The tail
starts at index N. Square summability is unchanged by a finite prefix. -/
namespace DeepThought.ScatterSplice
open ScatterShell
noncomputable section

def front (N : ℕ) (v : Scalar) : Fin N → ℝ := fun i => v i.val

def tail (N : ℕ) (v : Scalar) : Scalar := fun k => v (N+k)

def join {N : ℕ} (a : Fin N → ℝ) (v : Scalar) : Scalar :=
  fun i => if h : i < N then a ⟨i, h⟩ else v (i-N)

theorem front_join {N : ℕ} (a : Fin N → ℝ) (v : Scalar) :
    front N (join a v) = a := by
  funext i
  simp [front, join, i.isLt]

theorem tail_join {N : ℕ} (a : Fin N → ℝ) (v : Scalar) :
    tail N (join a v) = v := by
  funext k
  simp [tail, join]

theorem join_split (N : ℕ) (v : Scalar) : join (front N v) (tail N v) = v := by
  funext i
  unfold join
  split
  · rfl
  · rename_i h
    exact congrArg v (Nat.add_sub_of_le (Nat.le_of_not_gt h))

theorem continuous_tail (N : ℕ) : Continuous (tail N) :=
  continuous_pi fun k => continuous_apply (N+k)

theorem continuous_front (N : ℕ) : Continuous (front N) :=
  continuous_pi fun i => continuous_apply i.val

theorem continuous_join (N : ℕ) : Continuous (fun x : (Fin N → ℝ) × Scalar => join x.1 x.2) := by
  apply continuous_pi
  intro i
  by_cases hi : i < N
  · simp only [join, dite_eq_left hi]
    exact (continuous_apply (⟨i, hi⟩ : Fin N)).comp continuous_fst
  · simp only [join, dite_eq_right hi]
    exact (continuous_apply (i-N)).comp continuous_snd

theorem finite_tail_iff (N : ℕ) (v : Scalar) :
    ScatterShell.Finite (tail N v) ↔ ScatterShell.Finite v := by
  simpa only [ScatterShell.Finite, tail, Nat.add_comm N] using
    summable_nat_add_iff (f := fun n => (v n)^2) N

theorem mass_split (N : ℕ) {v : Scalar} (hv : ScatterShell.Finite v) :
    mass v = (∑ i : Fin N, (front N v i)^2) + mass (tail N v) := by
  unfold mass front tail
  rw [Fin.sum_univ_eq_sum_range (fun i => (v i)^2)]
  simpa only [Nat.add_comm N] using (Summable.sum_add_tsum_nat_add N hv).symm

end
end DeepThought.ScatterSplice
