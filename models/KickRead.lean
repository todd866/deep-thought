import KickGap

/-! For a resonant gap the observer can use the final first row directly.
No reconstruction of the missing trajectory is required. -/
namespace DeepThought.KickRead
open Function KickFlow KickChannel KickParity KickPeriod KickScale ArrayClock ArraySampling
variable {n : ℕ}

theorem third (d : Equiv.Perm (Fin n)) (x : Pair n) :
    parity d (run d 3 x).2 = parity d x.2 := by
  change parity d (shift d (shift d (x.1+x.2) +
    shift d (x.2 + shift d (x.1+x.2)))) = _
  rw [shifted,map_add,shifted,shifted,map_add (parity d) x.2,shifted,← map_add,← map_add]
  have h : x.1 + x.2 + (x.2 + (x.1+x.2)) = x.2 := by
    rw [add_left_comm,twice,add_zero]
  rw [h]

theorem later (d : Equiv.Perm (Fin n)) (m : ℕ) (x : Pair n) :
    parity (d^(2^m)) (run d (3*2^m) x).2 = parity (d^(2^m)) x.2 := by
  obtain ⟨y,rfl⟩ := (coords n).surjective x
  have keep (z : State n) : (coords n (encode d m z)).2 = (coords n z).2 := by
    funext j
    exact congrArg digit (trailing d m z j)
  rw [mul_comm,← physical,← keep,conjugate,physical,third,keep]

theorem earlier (d : Equiv.Perm (Fin n)) (m : ℕ) (x : Pair n) :
    parity (d^(2^m)) (run d (3*2^m) x).1 = parity (d^(2^m)) x.1 := by
  obtain ⟨y,rfl⟩ := (invertible d 1).2 x
  change parity _ ((tick d)^[3*2^m] (tick d y)).1 = parity _ y.2
  rw [← iterate_succ_apply,iterate_succ_apply']
  exact later d m y

theorem many (d : Equiv.Perm (Fin n)) (m k : ℕ) (x : Pair n) :
    parity (d^(2^m)) (run d (3*2^m*k) x).1 = parity (d^(2^m)) x.1 := by
  induction k with
  | zero => simp [run]
  | succ k ih =>
    rw [Nat.mul_succ,add_comm,run,iterate_add_apply]
    exact (earlier d m _).trans ih

theorem reads (d : Equiv.Perm (Fin n)) (m k : ℕ) (x z : Pair n)
    (ok : Can (run d (3*2^m*k)) x z) :
    parity (d^(2^m)) z.1 = parity (d^(2^m)) x.1 := by
  have fst (u v : Pair n) (h : Near u v) : u.1 = v.1 :=
    h.elim (fun e => congrArg Prod.fst e) And.left
  rcases ok with ⟨y,h,rfl⟩ | h
  · rw [many,fst _ _ h]
  · rw [← fst _ _ h,many]

end DeepThought.KickRead
