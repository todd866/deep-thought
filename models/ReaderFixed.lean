import ReaderQuotient
import ReaderClock

/-! Compare the same extra clock tick with and without the ability
to aim it at the triple whose parity failed. -/
namespace DeepThought.ReaderFixed
open ReaderTree ReaderRetry ReaderDecision ReaderQuotient ReaderClock ArrayClock Finset
variable {n : ℕ} {A : Type*}

def Fixed (i : Fin n) (label : Config n → A) :=
  ∃ judge : Log n → Bool → A, ∀ x r b,
    tally r x + miss b (row x i) ≤ 1 → judge r b = label x

theorem attainable (i : Fin n) : Fixed i (fun x => row x i) := by
  refine ⟨fun r b => if (r i).2.2 = ((r i).1 ^^ (r i).2.1) then (r i).1 else b,?_⟩
  intro x r b h
  have hi := one r x i
  dsimp only
  split
  · rename_i valid
    exact congrArg Prod.fst (detect (r i) (x i) (by omega) (fun bad => bad valid)).symm
  · rename_i invalid
    have nonzero : errors (r i) (x i) ≠ 0 := fun e => (sound _ _ e).1 invalid
    have e : miss b (row x i) = 0 := by omega
    simpa [miss] using e

def common (x y : Letter) : Triple :=
  (x.1, if x.1 = y.1 then x.2 else y.2, y.1 ^^ y.2)

theorem close : ∀ x y, errors (common x y) x ≤ 1 ∧ errors (common x y) y ≤ 1 := by
  decide

theorem adjacent {i : Fin n} {label : Config n → A} (ok : Fixed i label)
    (x y : Config n) (j : Fin n) (same : row x i = row y i)
    (rest : ∀ k, k ≠ j → x k = y k) : label x = label y := by
  obtain ⟨judge,h⟩ := ok
  let r : Log n := fun k => common (x k) (y k)
  have left : tally r x ≤ 1 := by
    unfold tally
    rw [sum_eq_single j]
    · exact (close _ _).1
    · intro k _ ne
      simp [r,common,rest k ne,errors,miss]
    · simp
  have right : tally r y ≤ 1 := by
    unfold tally
    rw [sum_eq_single j]
    · exact (close _ _).2
    · intro k _ ne
      simp [r,common,rest k ne,errors,miss]
    · simp
  exact (h x r (row x i) (by simpa [miss] using left)).symm.trans
    (h y r _ (by simpa [same,miss] using right))

theorem exactly (i : Fin n) (label : Config n → A) :
    Fixed i label ↔ ∃ f : Bool → A, ∀ x, label x = f (row x i) := by
  constructor
  · intro ok
    refine ⟨fun a => label (fun _ => (a,false)),fun x => ?_⟩
    let pin (z : Config n) : Config n :=
      fun j => if j = i then (row x i,(z j).2) else z j
    have eq (u v : Config n) (j : Fin n) (h : ∀ k, k ≠ j → u k = v k) :
        label (pin u) = label (pin v) := by
      apply adjacent ok (pin u) (pin v) j
      · simp [pin,row]
      · intro k ne
        simp [pin,h k ne]
    have a : pin x = x := by
      funext j
      by_cases e : j = i <;> simp [pin,row,e]
    let z : Config n := fun _ => (row x i,false)
    have b : pin z = z := by funext j; simp [pin,z]
    have h := connected (fun u => label (pin u)) eq x z
    rwa [a,b] at h
  · rintro ⟨f,h⟩
    obtain ⟨judge,yes⟩ := attainable i
    exact ⟨fun r b => f (judge r b),fun x r b valid =>
      (congrArg f (yes x r b valid)).trans (h x).symm⟩

/-- The protected row is the physical second-cell snapshot after the
first sampling interval. All sites share the same phase on the retry. -/
theorem snapshot (d : Equiv.Perm (Fin n)) (m : ℕ) (closed : d^(2^m) = 1)
    (x : State n) (j : Fin n) (k : ℕ) :
    observed d m (3*k) j x = row (chart d m x) j := by
  rw [physical d m closed,ReaderBlocks.actual]
  simp [ReaderBlocks.pulse,row]

end DeepThought.ReaderFixed
