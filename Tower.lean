/- One bit per scale. Same local shift law, two different spaces of states.
   No compactness theorem, measure or physical evolution is assumed. -/
namespace Tower

abbrev Bits := Nat → Bool
def bit (b : Bool) : Nat := if b then 1 else 0

def Fits (b : Bits) (x : Nat → Nat) (n : Nat) : Prop :=
  x n = 2 * x (n+1) + bit (b n)

structure Registers (b : Bits) where
  state : Nat → Nat
  step : ∀ n, Fits b state n

def encode (b : Bits) (N : Nat) (n : Nat) : Nat :=
  if n < N then 2 * encode b N (n+1) + bit (b n) else 0
termination_by N - n

theorem every_prefix (b : Bits) (N : Nat) :
    ∃ x, ∀ n < N, Fits b x n := by
  refine ⟨encode b N, ?_⟩
  intro n hn
  unfold Fits
  rw [encode, ite_eq_left hn]

-- At most x(0) nonzero stages are possible, even without fixing a word size.
theorem drains {b : Bits} (w : Registers b) (n : Nat) :
    w.state n ≤ w.state 0 - n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have h := w.step n
    unfold Fits at h
    omega

theorem realizable_iff (b : Bits) :
    Nonempty (Registers b) ↔ ∃ N, ∀ n ≥ N, b n = false := by
  constructor
  · rintro ⟨w⟩
    refine ⟨w.state 0, ?_⟩
    intro n hn
    have h := w.step n
    have d := drains w n
    unfold Fits bit at h
    cases e : b n with
    | false => rfl
    | true => simp only [e, ↓reduceIte] at h; omega
  · rintro ⟨N, tail⟩
    refine ⟨encode b N, ?_⟩
    intro n
    unfold Fits
    by_cases h : n < N
    · rw [encode, ite_eq_left h]
    · rw [encode, ite_eq_right h, encode, ite_eq_right (by omega),
          tail n (by omega)]
      rfl

-- Each natural register can be replaced by an infinite binary stream.
-- Dropping the low bit is the bonding map.
structure Streams (b : Bits) where
  state : Nat → Bits
  low : ∀ n, state n 0 = b n
  drop : ∀ n i, state n (i+1) = state (n+1) i

def completion (b : Bits) : Streams b where
  state n i := b (n+i)
  low _ := rfl
  drop n i := congrArg b (by omega)

theorem forced {b : Bits} (w : Streams b) (n i : Nat) :
    w.state n i = b (n+i) := by
  induction i generalizing n with
  | zero => exact w.low n
  | succ i ih => rw [w.drop, ih, show n+1+i = n+(i+1) by omega]

-- Every finite set of tests is covered by a sufficiently long prefix.
theorem finite_tests (b : Bits) (tests : List Nat) :
    ∃ x, ∀ n ∈ tests, Fits b x n := by
  obtain ⟨x,h⟩ := every_prefix b (tests.sum+1)
  refine ⟨x, fun n hn => h n ?_⟩
  suffices ∀ l : List Nat, n ∈ l → n ≤ l.sum from Nat.lt_succ_of_le (this tests hn)
  intro l
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.mem_cons, List.sum_cons]
    rintro (rfl | h')
    · omega
    · have := ih h'; omega

theorem perpetual : ¬ Nonempty (Registers (fun _ => true)) := by
  intro h
  obtain ⟨N,t⟩ := (realizable_iff _).mp h
  exact Bool.noConfusion (t N (Nat.le_refl N))

end Tower
