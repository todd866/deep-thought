import ScatterArrow
import ScatterHistory

/-! The centred state energy of each coordinate is determined by its
complete history. It charges both the squared amplitude and the squared
change between successive ticks. The present is counted exactly once. -/

namespace DeepThought.ScatterEnvelope
open Function ScatterGate ScatterLine ScatterConsensus ScatterHistory
noncomputable section

/-- One half of the history includes the entire initial sample.
The boundary correction comes from the actual value at zero. -/
theorem half (x u : ℕ → ℝ) (h : ∀ n, x (n+1) = 3/5 * x n + 4/5 * u n)
    (hu : Summable (fun n => (u n)^2)) :
    (∑' n, (u n)^2) = (1/4 : ℝ) * (∑' n, (x n)^2) - (5/8 : ℝ) * (x 0)^2 +
      (15/16 : ℝ) * (∑' n, (x (n+1) - x n)^2) := by
  have eq (n : ℕ) : (x n - 2 * u n)^2 = (25/4 : ℝ) * (x (n+1) - x n)^2 := by
    rw [h]
    ring
  have b := ScatterPower.balance x u h hu
  simp only [eq, tsum_mul_left] at b
  linarith

/-- Finite energy of a scalar sequence also controls all adjacent changes. -/
theorem increments {x : ℤ → ℝ} (hx : Summable (fun k => (x k)^2)) :
    Summable (fun k => (x (k+1) - x k)^2) := by
  have next := hx.comp_injective (show Injective (fun k : ℤ => k + 1) by
    intro a b eq
    exact add_right_cancel eq)
  refine Summable.of_nonneg_of_le (fun k => sq_nonneg (x (k+1) - x k)) ?_
    ((next.mul_left 2).add (hx.mul_left 2))
  intro k
  simp only [comp_apply]
  linarith [sq_nonneg (x (k+1) + x k)]

/-- Split the variation at the present. An edge indexed by −(n+1)
joins observations −(n+1) and −n in reverse order. -/
private theorem split_changes (x : ℤ → ℝ) (hx : Summable (fun k => (x k)^2)) :
    (∑' k : ℤ, (x (k+1) - x k)^2) =
      (∑' n : ℕ, (x ↑(n+1) - x n)^2) +
      (∑' n : ℕ, (x (-↑(n+1)) - x (-n))^2) := by
  have d := increments hx
  rw [tsum_of_nat_of_neg_add_one (f := fun k : ℤ => (x (k+1) - x k)^2)
    (d.comp_injective Nat.cast_injective) (d.comp_injective (@Int.negSucc.inj))]
  simp only [Nat.cast_add, Nat.cast_one]
  congr 1
  apply tsum_congr
  intro n
  rw [show -((n : ℤ)+1)+1 = -n by omega, sub_sq_comm]

/-- Forward and backward recurrences use the same present reading.
Their boundary terms combine with that reading's state energy. -/
theorem two_sided (x : ℤ → ℝ) (u v : ℕ → ℝ)
    (hp : ∀ n : ℕ, x ↑(n+1) = 3/5 * x n + 4/5 * u n)
    (hm : ∀ n : ℕ, x (-↑(n+1)) = 3/5 * x (-n) + 4/5 * v n)
    (hu : Summable (fun n => (u n)^2)) (hv : Summable (fun n => (v n)^2)) :
    (x 0)^2 + (∑' n, (u n)^2) + (∑' n, (v n)^2) =
      (1/4 : ℝ) * (∑' k : ℤ, (x k)^2) +
      (15/16 : ℝ) * (∑' k : ℤ, (x (k+1) - x k)^2) := by
  have p := (ScatterPower.summable_iff (fun n : ℕ => x n) u hp).mpr hu
  have m := (ScatterPower.summable_iff (fun n : ℕ => x (-n)) v hm).mpr hv
  have hx : Summable (fun k => (x k)^2) := Summable.of_nat_of_neg p m
  rw [split_changes x hx, Summable.tsum_of_nat_of_neg (f := fun k : ℤ => (x k)^2) p m,
    half (fun n : ℕ => x n) u hp hu, half (fun n : ℕ => x (-n)) v hm hv]
  simp only [Nat.cast_zero, neg_zero]
  ring

variable {ι : Type} [Fintype ι]

def trace (s : State ι) (i : ι) : ℤ → ℝ
  | .ofNat n => err (step^[n] s).1 i
  | .negSucc n => err (undo^[n+1] s).1 i

theorem trace_nat (s : State ι) (i : ι) (n : ℕ) :
    trace s i n = err (step^[n] s).1 i := rfl

theorem trace_neg (s : State ι) (i : ι) (n : ℕ) :
    trace s i (-n) = err (undo^[n] s).1 i := by cases n <;> rfl

def cost (s : State ι) (i : ι) : ℝ :=
  (err s.1 i)^2 + (∑' n, (err (s.2.1 n) i)^2) + (∑' n, (err (s.2.2 n) i)^2)

variable [Nonempty ι]

private theorem incoming {u : Line ι} (hu : finiteLine u) (i : ι) :
    Summable (fun n => (err (u n) i)^2) :=
  (coordinates _).mp (centered hu) i

private theorem past_step (s : State ι) (i : ι) (n : ℕ) :
    trace s i (-↑(n+1)) = 3/5 * trace s i (-n) + 4/5 * err (s.2.2 n) i := by
  rw [trace_neg, trace_neg, ScatterArrow.backward, ScatterArrow.backward]
  exact recurrence (ScatterArrow.reverse s) i n

theorem trace_summable {s : State ι} (hs : FiniteEnergy s) (i : ι) :
    Summable (fun k : ℤ => (trace s i k)^2) := by
  apply Summable.of_nat_of_neg
  · exact (ScatterPower.summable_iff _ _ (recurrence s i)).mpr (incoming hs.1 i)
  · exact (ScatterPower.summable_iff (fun n : ℕ => trace s i (-n)) _
      (past_step s i)).mpr (incoming hs.2 i)

theorem balance {s : State ι} (hs : FiniteEnergy s) (i : ι) :
    cost s i = (1/4 : ℝ) * (∑' k : ℤ, (trace s i k)^2) +
      (15/16 : ℝ) * (∑' k : ℤ, (trace s i (k+1) - trace s i k)^2) :=
  two_sided (trace s i) (fun n => err (s.2.1 n) i) (fun n => err (s.2.2 n) i)
    (recurrence s i) (past_step s i) (incoming hs.1 i) (incoming hs.2 i)

/-- Every pair of adjacent samples contributes at most twice the sum
of their squares. Each sample belongs to two pairs. -/
private theorem changes_le {x : ℤ → ℝ} (hx : Summable (fun k => (x k)^2)) :
    (∑' k : ℤ, (x (k+1) - x k)^2) ≤ 4 * (∑' k : ℤ, (x k)^2) := by
  have hs : Summable (fun k : ℤ => (x (k+1))^2) :=
    hx.comp_injective (Equiv.addRight (1 : ℤ)).injective
  have eq : (∑' k : ℤ, (x (k+1))^2) = ∑' k : ℤ, (x k)^2 :=
    (Equiv.addRight (1 : ℤ)).tsum_eq (fun k => (x k)^2)
  refine le_trans ((increments hx).tsum_le_tsum ?_ ((hs.mul_left 2).add (hx.mul_left 2))) ?_
  · intro k
    linarith [sq_nonneg (x (k+1) + x k)]
  · rw [(hs.mul_left 2).tsum_add (hx.mul_left 2), tsum_mul_left, tsum_mul_left, eq]
    linarith

theorem bounds {s : State ι} (hs : FiniteEnergy s) (i : ι) :
    cost s i / 4 ≤ (∑' k : ℤ, (trace s i k)^2) ∧
      (∑' k : ℤ, (trace s i k)^2) ≤ 4 * cost s i := by
  rw [balance hs i]
  have lo : 0 ≤ ∑' k : ℤ, (trace s i (k+1) - trace s i k)^2 :=
    tsum_nonneg (fun _ => sq_nonneg _)
  constructor <;> linarith [changes_le (trace_summable hs i)]

private theorem line_cost {u : Line ι} (hu : finiteLine u) :
    (∑ i, ∑' n, (err (u n) i)^2) = stored (fun n => err (u n)) :=
  (Summable.tsum_finsetSum (f := fun i n => (err (u n) i)^2)
    (s := Finset.univ) (fun i _ => incoming hu i)).symm

theorem sum_cost {s : State ι} (hs : FiniteEnergy s) :
    (∑ i, cost s i) = ScatterGate.sq (err s.1) +
      stored (fun n => err (s.2.1 n)) + stored (fun n => err (s.2.2 n)) := by
  simp only [cost, Finset.sum_add_distrib, line_cost hs.1, line_cost hs.2, ScatterGate.sq]

theorem total_balance {s : State ι} (hs : FiniteEnergy s) :
    ScatterGate.sq (err s.1) + stored (fun n => err (s.2.1 n)) +
      stored (fun n => err (s.2.2 n)) =
    (1/4 : ℝ) * (∑ i, ∑' k : ℤ, (trace s i k)^2) +
      (15/16 : ℝ) * (∑ i, ∑' k : ℤ, (trace s i (k+1) - trace s i k)^2) := by
  rw [← sum_cost hs]
  simp only [balance hs, Finset.sum_add_distrib, Finset.mul_sum]

end
end DeepThought.ScatterEnvelope
