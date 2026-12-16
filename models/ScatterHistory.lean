import ScatterConsensus
import ScatterPower

/-! Exactly which assembly histories occur on a finite-energy line?
The conserved mean fixes the constant part. Every square-summable
history of deviations is realizable, with no further consistency law. -/
namespace DeepThought.ScatterHistory
open ScatterGate ScatterLine ScatterConsensus
noncomputable section

variable {ι : Type} [Fintype ι]

theorem coordinates (u : Line ι) :
    finiteLine u ↔ ∀ i, Summable (fun n => (u n i)^2) := by
  constructor
  · intro h i
    exact Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n =>
      Finset.single_le_sum (f := fun k => (u n k)^2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ i)) h
  · intro h
    exact summable_sum (f := fun i n => (u n i)^2) (fun i _ => h i)

variable [Nonempty ι]

theorem centered {u : Line ι} (hu : finiteLine u) :
    finiteLine (fun n => err (u n)) := by
  refine Summable.of_nonneg_of_le (fun _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    (fun n => ?_) hu
  change ScatterGate.sq (err (u n)) ≤ ScatterGate.sq (u n)
  exact le_trans (le_add_of_nonneg_left
    (mul_nonneg (Nat.cast_nonneg (Fintype.card ι)) (sq_nonneg (avg (u n))))) (split_sq (u n)).ge

/-- This is the only possible centred input for a given assembly history. -/
def input (v : Line ι) : Line ι := fun n i =>
  (5/4)*err (v (n+1)) i - (3/4)*err (v n) i

theorem input_mean (v : Line ι) (n : ℕ) : avg (input v n) = 0 := by
  simp [input, avg, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_err]

theorem forced (s : State ι) (n : ℕ) :
    input (fun k => (step^[k] s).1) n = err (s.2.1 n) := by
  funext i
  rw [input, recurrence]
  ring

theorem play (v : Line ι) (hm : ∀ n, avg (v n) = avg (v 0)) (n : ℕ) :
    (step^[n] (v 0, input v, 0)).1 = v n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', step, head, zero_add, ih]
    change visible (v n) (input v n) = v (n+1)
    funext i
    simp only [visible, err, input_mean, sub_zero]
    rw [input]
    unfold err
    rw [hm (n+1), hm n]
    ring

/-- The range of the observation map on finite-energy states. -/
theorem realizable (v : Line ι) :
    (∃ s : State ι, FiniteEnergy s ∧ ∀ n, (step^[n] s).1 = v n) ↔
    (∀ n, avg (v n) = avg (v 0)) ∧ (∀ i, Summable (fun n => (err (v n) i)^2)) := by
  constructor
  · rintro ⟨s, hs, h⟩
    constructor
    · intro n
      rw [← h n, ← h 0, mean]
      rfl
    · intro i
      have hu := (coordinates _).mp (centered hs.1) i
      simp only [← h]
      exact (ScatterPower.summable_iff _ _ (recurrence s i)).mpr hu
  · rintro ⟨hm, hx⟩
    refine ⟨(v 0, input v, 0), ⟨(coordinates _).mpr ?_, ?_⟩, play v hm⟩
    · intro i
      refine (ScatterPower.summable_iff (fun n => err (v n) i)
        (fun n => input v n i) ?_).mp (hx i)
      intro n
      unfold input
      ring
    · simp [finiteLine, ScatterGate.sq]

end
end DeepThought.ScatterHistory
