import ReaderBlocks

/-! The observations used by the coding bounds are exactly the second
cells on a dyadic clock whenever the corresponding wiring power is one. -/
namespace DeepThought.ReaderClock
open Function ArrayClock ArraySampling ReaderTree ReaderBlocks
variable {n : ℕ}

def letters (n : ℕ) : State n ≃ Config n where
  toFun x j := (x j 0 ^^ x j 1,x j 0)
  invFun a j := word (a j).2 ((a j).1 ^^ (a j).2)
  left_inv x := by
    apply same <;> intro j <;> simp [word]
    cases x j 0 <;> cases x j 1 <;> rfl
  right_inv a := by
    funext j
    simp [word]
    rcases a j with ⟨u,v⟩
    cases u <;> cases v <;> rfl

def chart (d : Equiv.Perm (Fin n)) (m : ℕ) : State n ≃ Config n :=
  (encode d m).trans (letters n)

def rotate (a : Letter) := (a.2,a.1 ^^ a.2)

theorem tick (x : State n) (j : Fin n) :
    letters n (round 1 x) j = rotate (letters n x j) := by
  change (x j 1 ^^ (x j 0 ^^ x j 1),x j 1) = (x j 0,(x j 0 ^^ x j 1) ^^ x j 0)
  cases (x j 0) <;> cases (x j 1) <;> rfl

theorem shift (k : ℕ) (a : Letter) : pulse k (rotate a) = pulse (k+1) a := by
  have small : ∀ r : Fin 3, ∀ z : Letter, pulse r.val (rotate z) = pulse (r.val+1) z := by
    decide
  have h := small ⟨k%3,by omega⟩ a
  simpa only [pulse,Nat.mod_add_mod,Nat.mod_mod] using h

theorem rotor (x : State n) (j : Fin n) (k : ℕ) :
    (round 1)^[k+1] x j 1 = pulse k (letters n x j) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply,ih,tick,shift]

def observed (d : Equiv.Perm (Fin n)) (m k : ℕ) (i : Fin n) (x : State n) :=
  (round d)^[2^m * (k+1)] x i 1

theorem physical (d : Equiv.Perm (Fin n)) (m : ℕ) (close : d^(2^m) = 1)
    (i : Fin n) (k : ℕ) (x : State n) :
    observed d m k i x = ask (probe i k) (chart d m x) := by
  have h := congrFun (ArraySampling.reading d i m (k+1) x) (Fin.last k)
  rw [close] at h
  rw [actual]
  exact h.trans (rotor (encode d m x) i k)

/-- For a single cycle of power-of-two length, spacing the readings
by one circuit gives precisely the required closure. -/
theorem circuit (d : Equiv.Perm (Fin n)) (i : Fin n) (len : minimalPeriod d i = n)
    (m : ℕ) (dyadic : n = 2^m) : d^(2^m) = 1 := by
  have onto : Surjective (fun k : Fin (minimalPeriod d i) => d^[k.val] i) := by
    apply ((Fintype.bijective_iff_injective_and_card _).mpr ?_).2
    refine ⟨fun a b e => Fin.ext ((iterate_eq_iterate_iff_of_lt_minimalPeriod
      a.isLt b.isLt).mp e),?_⟩
    simp [len]
  apply Equiv.ext
  intro j
  obtain ⟨k,rfl⟩ := onto j
  have per := (minimalPeriod_apply_iterate (d.injective.mem_periodicPts i) k.val).trans
    (len.trans dyadic)
  have h : d^[minimalPeriod d (d^[k.val] i)] (d^[k.val] i) = d^[k.val] i :=
    isPeriodicPt_minimalPeriod _ _
  rw [per] at h
  exact h

variable {I : Type*} [Fintype I]

def fixed (d : Equiv.Perm (Fin n)) (m : ℕ) (site : I → Fin n) (frame : I → ℕ)
    (x : State n) (i : I) := observed d m (frame i) (site i) x

theorem transfer (d : Equiv.Perm (Fin n)) (m : ℕ) (close : d^(2^m) = 1)
    (site : I → Fin n) (frame : I → ℕ) (e : ℕ) :
    ReaderDistance.Safe (fixed d m site frame) e ↔
    ReaderDistance.Safe (ReaderDistance.record (fun i => probe (site i) (frame i))) e := by
  have eq (x : State n) : fixed d m site frame x =
      ReaderDistance.record (fun i => probe (site i) (frame i)) (chart d m x) :=
    funext (fun i => physical d m close _ _ x)
  constructor
  · intro h a b r u v
    obtain ⟨x,rfl⟩ := (chart d m).surjective a
    obtain ⟨y,rfl⟩ := (chart d m).surjective b
    exact congrArg (chart d m) (h x y r (by rwa [eq]) (by rwa [eq]))
  · intro h x y r u v
    rw [eq] at u v
    exact (chart d m).injective (h _ _ r u v)

theorem fixed_budget (d : Equiv.Perm (Fin n)) (m : ℕ) (close : d^(2^m) = 1)
    (site : I → Fin n) (frame : I → ℕ) (e : ℕ)
    (ok : ReaderDistance.Safe (fixed d m site frame) e) : n*(3*e+2) ≤ Fintype.card I :=
  ReaderDistance.lower _ ((transfer d m close site frame e).mp ok)

theorem fixed_attain (d : Equiv.Perm (Fin n)) (m : ℕ) (close : d^(2^m) = 1) (e : ℕ) :
    ReaderDistance.Safe (fixed d m (fun r : Fin n × Fin (3*e+2) => r.1)
      (fun r => r.1.val*(3*e+2) + r.2.val)) e :=
  (transfer d m close _ _ e).mpr (serial e)

end DeepThought.ReaderClock
