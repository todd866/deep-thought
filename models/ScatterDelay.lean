import ScatterCode

/-! Two positive coordinates can first disagree arbitrarily late while
the initial mean and total squared amplitude are fixed. A single incoming
pulse is enough. The full dynamics preserve its energy at all times. -/
namespace DeepThought.ScatterDelay
open Function ScatterGate ScatterLine ScatterConsensus ScatterCode
noncomputable section

def pulse (L : ℕ) : Line Bool :=
  fun n i => if n = L then (if i then -2 else 2) else 0

def start (L : ℕ) : State Bool := (fun _ => 1, pulse L, 0)

private theorem cost (L : ℕ) : HasSum (fun n => ScatterGate.sq (pulse L n)) 8 := by
  have e : (fun n => ScatterGate.sq (pulse L n)) = fun n => if n = L then (8 : ℝ) else 0 := by
    funext n
    by_cases h : n = L <;> norm_num [ScatterGate.sq, Fintype.sum_bool, pulse, h]
  rw [e]
  exact hasSum_ite_eq L 8

theorem finite (L : ℕ) : FiniteEnergy (start L) := by
  refine ⟨(cost L).summable, ?_⟩
  simp [finiteLine, start, ScatterGate.sq]

theorem budget (L : ℕ) : total (start L) = 10 := by
  have hp : stored (pulse L) = 8 := (cost L).tsum_eq
  have hz : stored (0 : Line Bool) = 0 := by simp [stored, ScatterGate.sq]
  simp only [total, start, hp, hz]
  norm_num [ScatterGate.sq, Fintype.sum_bool]

theorem initial_mean (L : ℕ) : avg (start L).1 = 1 := constant_avg 1

private theorem empty_step (L n : ℕ) (hn : n ≠ L) (i : Bool) :
    (step^[n+1] (start L)).1 i = 2/5 + (3/5) * (step^[n] (start L)).1 i := by
  have empty : (start L).2.1 n = 0 := by funext j; simp [start, pulse, hn]
  rw [iterate_succ_apply', step, head, zero_add, empty]
  have zero : avg (0 : Vec Bool) = 0 := by simp [avg]
  simp only [visible, err, mean, initial_mean, zero, Pi.zero_apply]
  ring

/-- Until the pulse reaches the junction the visible history is constant. -/
theorem quiet (L n : ℕ) (hn : n ≤ L) : (step^[n] (start L)).1 = fun _ => 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext i
    rw [empty_step L n (by omega), ih (by omega)]
    norm_num

theorem kick (L : ℕ) (i : Bool) :
    (step^[L+1] (start L)).1 i = if i then -3/5 else 13/5 := by
  rw [iterate_succ_apply', step, head, zero_add, quiet L L le_rfl]
  cases i <;> norm_num [visible, err, avg, start, pulse, Fintype.sum_bool]

theorem rebound (L : ℕ) (i : Bool) :
    (step^[L+2] (start L)).1 i = if i then 1/25 else 49/25 := by
  rw [empty_step L (L+1) (by omega), kick]
  cases i <;> norm_num

/-- The first permanent agreement time is exactly L+2. -/
theorem deadline (L N : ℕ) :
    (∀ n ≥ N, ∀ i, 0 < (step^[n] (start L)).1 i) ↔ L + 2 ≤ N := by
  constructor
  · intro h
    by_contra bad
    have hp := h (L+1) (by omega) true
    rw [kick] at hp
    norm_num at hp
  · intro h n hn
    have h0 : L+2 ≤ n := le_trans h hn
    clear hn
    induction n, h0 using Nat.le_induction with
    | base =>
      intro i
      rw [rebound]
      cases i <;> norm_num
    | succ n hn ih =>
      intro i
      rw [empty_step L n (by omega)]
      linarith [ih i]

theorem recovers (L : ℕ) : Agrees (start L) 1 := by
  refine ⟨L+2, ?_⟩
  simpa using (deadline L (L+2)).mpr le_rfl

/-- Even seeing the exact constant prefix through a proposed deadline,
and knowing the energy and empty initial output, cannot certify stability. -/
theorem no_deadline :
    ¬ ∃ N : ℕ, ∀ s : State Bool, FiniteEnergy s → total s = 10 → s.2.2 = 0 →
      (∀ n ≤ N, (step^[n] s).1 = fun _ => 1) →
      ∀ n ≥ N, ∀ i, 0 < (step^[n] s).1 i := by
  rintro ⟨N, h⟩
  have bad := (deadline N N).mp (h (start N) (finite N) (budget N) rfl (quiet N))
  omega

/-- Conservation and local convergence exclude continuity of the total
at the perfectly settled state in the product topology. -/
theorem discontinuous : ¬ ContinuousAt total (settled Bool 1) := by
  intro hc
  have h : ContinuousAt total (settled Bool (avg (start 0).1)) := by
    rwa [initial_mean]
  have e := factor total (s := start 0) h (fun _ hs => conserved hs) (finite 0)
  rw [budget, initial_mean] at e
  norm_num [total, settled, stored, ScatterGate.sq, Fintype.sum_bool] at e

end
end DeepThought.ScatterDelay
