import ClockScale
namespace DeepThought.ClockLearning
open DeepThought.ClockCompletion DeepThought.ClockScale DeepThought.DyadicClock

-- Row k is the run at unknown resolution k. The learner sees the stage
-- number and readings, with no resolution label.
abbrev Learner := Nat → Nat → Nat

def observes (g : Learner) := ∀ k s, ∃ L : List Nat,
  ∀ j, sameFilm dial bank L k j → g k s = g j s

def learns (g : Learner) := ∀ k, ∃ S, ∀ s ≥ S, g k s = k

-- At stage s, take just one reading from the current sample (index 2^s).
def guess (s reading : Nat) := s - reading.log2
def estimate (k s : Nat) := guess s (move dial k (2^s) bank 0 (2^s))

theorem oneReading : observes estimate := by
  intro k s
  exact ⟨[2^s],fun j e => congrArg (guess s) (e (2^s) _ (by simp) 0)⟩

theorem timing (k s : Nat) : estimate k s = k ↔ k ≤ s := by
  constructor
  · intro h
    unfold estimate guess at h
    omega
  · intro le
    have atTick : move dial k (2^s) bank = DeepThought.ForwardClock.shift (2^(s-k)) bank := by
      have h := tick (p:=dial) (fun i => by unfold dial; omega)
        (x:=bank) (fun i t => Nat.add_mod_right t (dial i)) k (2^(s-k))
      rw [Nat.pow_sub_mul_pow 2 le] at h
      exact h
    have bound : 2^(s-k) < dial (2^s) := by
      have := Nat.pow_le_pow_right (n:=2) (by decide) (show s-k ≤ s by omega)
      unfold dial; omega
    unfold estimate guess
    rw [atTick]
    unfold DeepThought.ForwardClock.shift bank
    rw [Nat.zero_add,Nat.mod_eq_of_lt bound,Nat.log2_two_pow]
    omega

theorem eventual : learns estimate := fun k => ⟨k,fun s le => (timing k s).mpr le⟩

private theorem bundle {g : Learner} (h : observes g) (k t : Nat) :
    ∃ L : List Nat, ∀ j, sameFilm dial bank L k j → ∀ s ≤ t, g k s = g j s := by
  induction t with
  | zero =>
    obtain ⟨L,a⟩ := h k 0
    exact ⟨L,fun j e s le => by rw [show s=0 by omega]; exact a j e⟩
  | succ t ih =>
    obtain ⟨L,a⟩ := ih
    obtain ⟨M,b⟩ := h k (t+1)
    refine ⟨L++M,?_⟩
    intro j e s le
    by_cases lt : s ≤ t
    · exact a j (fun n i hi => e n i (List.mem_append.mpr (.inl hi))) s lt
    rw [show s=t+1 by omega]
    exact b j (fun n i hi => e n i (List.mem_append.mpr (.inr hi)))

-- Keep the largest estimate so far. This uses no new measurements.
def floorGuess (k : Nat) : Nat → Nat
  | 0 => estimate k 0
  | s+1 => max (floorGuess k s) (estimate k (s+1))

theorem monotoneGuess (k s : Nat) : floorGuess k s ≤ floorGuess k (s+1) := by
  simp only [floorGuess]; omega

theorem floorTiming (k s : Nat) :
    floorGuess k s ≤ min s k ∧ (floorGuess k s = k ↔ k ≤ s) := by
  have bound (t : Nat) : estimate k t ≤ min t k := by
    by_cases h : k ≤ t
    · rw [(timing k t).mpr h]; omega
    unfold estimate guess; omega
  induction s with
  | zero =>
    rw [floorGuess]; exact ⟨bound 0,timing k 0⟩
  | succ s ih =>
    have b := bound (s+1)
    have a := timing k (s+1)
    simp only [floorGuess]
    omega

theorem floorObserves : observes floorGuess := by
  intro k s
  obtain ⟨L,h⟩ := bundle oneReading k s
  refine ⟨L,?_⟩
  intro j e
  suffices ∀ t ≤ s, floorGuess k t = floorGuess j t from this s (by omega)
  intro t
  induction t with
  | zero => intro le; exact h j e 0 le
  | succ t ih =>
    intro le
    simp only [floorGuess,ih (by omega),h j e _ le]

theorem mimic {g : Learner} (h : observes g) (k t B : Nat) :
    ∃ j, k < j ∧ B < j ∧ ∀ s ≤ t, g k s = g j s := by
  obtain ⟨L,a⟩ := bundle h k t
  obtain ⟨r,pos,re⟩ := replay (I:=Nat) (A:=Nat) (p:=dial)
    (fun i => by unfold dial; omega) L
  have le : B+1 ≤ r*(B+1) := by simpa using Nat.mul_le_mul_right (B+1) pos
  exact ⟨k+r*(B+1),by omega,by omega,
    a _ (re bank (fun i t => Nat.add_mod_right t (dial i)) k (B+1))⟩

-- The waiting rule may depend on the displayed value and on the stage
-- at which the display first enters the designated interval.
def plateaus (wait : Nat → Nat → Nat) (run : Nat → Nat) : Nat → Nat → Nat → Prop
  | 0, last, v => ∃ s, last = s + wait s v ∧ ∀ t, s ≤ t → t ≤ last → run t = v
  | r+1, last, v => ∃ old u s, plateaus wait run r old u ∧ old < s ∧ u < v ∧
      last = s + wait s v ∧ ∀ t, s ≤ t → t ≤ last → run t = v

private theorem transport {wait : Nat → Nat → Nat} {a b : Nat → Nat}
    (r last v : Nat) (h : plateaus wait a r last v) (e : ∀ t ≤ last, a t=b t) :
    plateaus wait b r last v := by
  induction r generalizing last v with
  | zero =>
    obtain ⟨s,endAt,flat⟩ := h
    exact ⟨s,endAt,fun t lo hi => (e t hi).symm.trans (flat t lo hi)⟩
  | succ r ih =>
    obtain ⟨old,u,s,prior,lt,inc,endAt,flat⟩ := h
    exact ⟨old,u,s,ih old u prior (fun t ht => e t (by omega)),lt,inc,endAt,
      fun t lo hi => (e t hi).symm.trans (flat t lo hi)⟩

-- r false plateaus followed by a correct one on a single fixed input.
theorem revisions {g : Learner} (h : observes g) (ok : learns g)
    (wait : Nat → Nat → Nat) (r : Nat) :
    ∃ k last, plateaus wait (g k) r last k := by
  induction r with
  | zero =>
    obtain ⟨s,good⟩ := ok 0
    exact ⟨0,s+wait s 0,s,rfl,fun t ht _ => good t ht⟩
  | succ r ih =>
    obtain ⟨k,last,prev⟩ := ih
    obtain ⟨j,lt,_,eq⟩ := mimic h k last last
    obtain ⟨u,good⟩ := ok j
    let s := u+last+1
    exact ⟨j,s+wait s j,last,k,s,transport r last k prev eq,by unfold s; omega,lt,
      rfl,fun t ht _ => good t (by unfold s at ht; omega)⟩
end DeepThought.ClockLearning
