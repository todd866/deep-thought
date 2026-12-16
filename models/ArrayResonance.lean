import ArrayClock

/-! Observing all sites can still fail. A uniform three-cycle is invisible
at every multiple of three, even when the stride is coprime to the ring size. -/
namespace DeepThought.ArrayResonance
open ArrayClock Function
variable {n : ℕ}

def uniform (n : ℕ) (a b : Bool) : State n := fun _ => word a b

theorem advance (d : Equiv.Perm (Fin n)) (a b : Bool) :
    round d (uniform n a b) = uniform n b (a ^^ b) := by
  rfl

theorem third (d : Equiv.Perm (Fin n)) (a b : Bool) (k : ℕ) :
    (round d)^[3*k] (uniform n a b) = uniform n a b := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ,iterate_succ_apply',iterate_succ_apply',iterate_succ_apply',ih]
    cases a <;> cases b <;> rfl

/-- Distinct states agree at every site on the slow clock.
One off-clock sample distinguishes the pair. -/
theorem blind (d : Equiv.Perm (Fin n)) (i : Fin n) :
    ∃ x y : State n, x ≠ y ∧
      (∀ k : ℕ, ∀ j, (round d)^[3*k] x j 1 = (round d)^[3*k] y j 1) ∧
      round d x i 1 ≠ round d y i 1 := by
  refine ⟨uniform n true false,uniform n false false,?_,?_,?_⟩
  · intro e
    have bad : true = false := congrArg (fun z : State n => z i 0) e
    contradiction
  · intro k j
    rw [third,third]
    rfl
  · exact (by decide : true ≠ false)

end DeepThought.ArrayResonance
