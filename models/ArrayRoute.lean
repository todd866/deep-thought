import ArrayRepair

/-! A single movable reader can take the same number of samples at
exactly the same clock ticks as the stationary reader. Travel is free
in this model. Each site gets one uninterrupted block of measurements. -/
namespace DeepThought.ArrayRoute
open Function ArrayTrace ArrayWindow ArraySector ArrayClock ArraySampling ArrayRepair
variable {n : ℕ}

/-- A block starts after an arbitrary number of sampling intervals. -/
def block (d : Equiv.Perm (Fin n)) (i : Fin n) (m t offset : ℕ) (x : State n)
    (k : Fin t) := (round d)^[2^m * (offset + (k.val+1))] x i 1

theorem shift (d : Equiv.Perm (Fin n)) (i : Fin n) (m t offset : ℕ) (x : State n) :
    block d i m t offset x =
      scan (round (d^(2^m))) i t ((round (d^(2^m)))^[offset] (encode d m x)) := by
  funext k
  let r : Fin (offset+t) := ⟨offset+k.val,by omega⟩
  have e := congrFun (ArraySampling.reading d i m (offset+t) x) r
  simp only [samples,scan,listen,r,add_assoc] at e
  unfold block scan listen
  rw [e, Nat.add_comm offset, iterate_add_apply]

theorem same_answers (d : Equiv.Perm (Fin n)) (i : Fin n) (m t offset : ℕ)
    (enough : 2 * (minimalPeriod d i / Nat.gcd (minimalPeriod d i) (2^m)) ≤ t)
    (x y : State n) :
    block d i m t offset x = block d i m t offset y ↔
      samples d i m t x = samples d i m t y := by
  rw [shift,shift,ArraySampling.exact d i m t enough]
  rw [← period] at enough
  rw [observation (law _) i _ _ t enough]
  exact fixed_time (law _) (fun _ => Equiv.Perm.sameCycle_symm_apply_right) offset

def route (d : Equiv.Perm (Fin n)) (i : Fin n) (m : ℕ) (x : State n)
    (r : Fin (n.gcd (2^m))) : Fin (2 * (n / n.gcd (2^m))) → Bool :=
  block d (d^[r.val] i) m _ (r.val * (2 * (n / n.gcd (2^m)))) x

theorem mobile (d : Equiv.Perm (Fin n)) (i : Fin n) (len : minimalPeriod d i = n) (m : ℕ) :
    Bijective (route d i m) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,(Fintype.bijective_iff_injective_and_card _ |>.mp (repair d i len m)).2⟩
  intro x y eq
  apply (repair d i len m).1
  funext r
  have per := (minimalPeriod_apply_iterate (d.injective.mem_periodicPts i) r.val).trans len
  exact (same_answers d (d^[r.val] i) m (2 * (n / n.gcd (2^m))) _
    (by rw [per]) x y).mp (congrFun eq r)

end DeepThought.ArrayRoute
