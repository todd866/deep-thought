import DyadicClock
namespace DeepThought.ClockLatch
open DeepThought.ClockCompletion DeepThought.DyadicClock

-- With access to phase n % P, identical memory and phase force
-- identical output and next memory. Only reachable states matter.
def realizes (N P M : Nat) (mem : Nat → Nat) :=
  (∀ n, mem n < M) ∧ ∀ i j, i%P=j%P → mem i=mem j →
    ((N ≤ i ↔ N ≤ j) ∧ mem (i+1)=mem (j+1))

private theorem separate {N P M : Nat} {mem : Nat → Nat}
    (h : realizes N P M mem) {i j : Nat} (lt : i < j) (pre : i < N)
    (eq : i%P=j%P) : mem i ≠ mem j := by
  intro same
  have future (k : Nat) : mem (i+k)=mem (j+k) ∧ (N ≤ i+k ↔ N ≤ j+k) := by
    induction k with
    | zero => exact ⟨same,(h.2 i j eq same).1⟩
    | succ k ih =>
      have phase (r : Nat) : (i+r)%P=(j+r)%P := by
        rw [Nat.add_mod,eq,← Nat.add_mod]
      have a := (h.2 _ _ (phase k) ih.1).2
      exact ⟨a,(h.2 _ _ (phase (k+1)) a).1⟩
  have := (future (N-1-i)).2
  omega

def need (N P : Nat) := (N-1)/P + 2

theorem lower {N P M : Nat} (pos : 0 < N) (hp : 0 < P) {mem : Nat → Nat}
    (h : realizes N P M mem) : need N P ≤ M := by
  let f := fun j => mem (j*P)
  have inj (i j : Nat) (hi : i < need N P) (lt : j < i) : f j ≠ f i := by
    have a : j ≤ (N-1)/P := by unfold need at hi; omega
    have b := Nat.mul_le_of_le_div P j (N-1) a
    exact separate h (Nat.mul_lt_mul_of_pos_right lt hp) (by omega) (by simp)
  have nd : ((List.range (need N P)).map f).Nodup := by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ (List.nodup_iff_pairwise_ne.mp List.nodup_range)
    intro i j hi hj ne
    rcases Nat.lt_or_gt_of_ne ne with lt|lt
    · exact inj j i (List.mem_range.mp hj) lt
    · exact Ne.symm (inj i j (List.mem_range.mp hi) lt)
  have sub : ((List.range (need N P)).map f) ⊆ List.range M := by
    intro v hv
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hv
    exact List.mem_range.mpr (h.1 _)
  simpa using nd.length_le_of_subset sub

def counter (N P n : Nat) := if n < N then n/P else (N-1)/P+1

theorem exactCost (N P M : Nat) (pos : 0 < N) (hp : 0 < P) :
    (∃ mem, realizes N P M mem) ↔ need N P ≤ M := by
  constructor
  · rintro ⟨mem,h⟩; exact lower pos hp h
  · intro bound
    unfold need at bound
    have small (n : Nat) (hn : n < N) : n/P ≤ (N-1)/P :=
      Nat.div_le_div_right (by omega)
    refine ⟨counter N P,?_,?_⟩
    · intro i
      unfold counter; split
      · have := small i (by omega); omega
      · omega
    intro i j phase same
    unfold counter at same
    split at same <;> split at same
    · have a := Nat.mod_add_div i P
      have b := Nat.mod_add_div j P
      rw [phase,same] at a
      have : i=j := by omega
      subst j; exact ⟨Iff.rfl,rfl⟩
    · have := small i (by omega); omega
    · have := small j (by omega); omega
    · exact ⟨by omega,by unfold counter; split <;> split <;> first | rfl | omega⟩

theorem finiteLimit {P M : Nat} (hp : 0 < P)
    (h : ∀ k, ∃ mem, realizes (2^k) P M mem) : False := by
  have b := (exactCost (2^(M*P)) P M (Nat.pow_pos (by omega)) hp).mp (h _)
  have big : M*P < 2^(M*P) := Nat.lt_two_pow_self
  have z : M ≤ (2^(M*P)-1)/P := (Nat.le_div_iff_mul_le hp).mpr (by omega)
  unfold need at b; omega

-- The detector sees one Boolean event, after the current sample arrives.
def sensor (k i n : Nat) : Prop := move dial k n bank 0 i = 1

def latched (k i : Nat) : Nat → Prop
  | 0 => False
  | n+1 => latched k i n ∨ sensor k i (n+1)

theorem firstHit (k i : Nat) (large : 2^k < dial i) {n : Nat} (hn : n ≤ 2^k) :
    sensor k i n ↔ n=2^k := by
  have odd : dial i%2=1 := by unfold dial; omega
  have pos : 0 < 2^k := Nat.pow_pos (by omega)
  change (0+offset (dial i) k n)%dial i = 1 ↔ _
  rw [Nat.zero_add]
  constructor
  · intro hit
    have a : (offset (dial i) k n * 2^k)%dial i=n%dial i := by
      unfold offset; rw [Nat.mul_right_comm]; exact reduce _ k n odd
    rw [Nat.mul_mod,hit,Nat.one_mul,Nat.mod_mod,
      Nat.mod_eq_of_lt large,Nat.mod_eq_of_lt (by omega : n < dial i)] at a
    exact a.symm
  · rintro rfl
    simpa [Nat.mod_eq_of_lt (by omega : 1 < dial i)] using reduce (dial i) k 1 odd

theorem permanent (k i : Nat) (large : 2^k < dial i) (n : Nat) :
    latched k i n ↔ 2^k ≤ n := by
  induction n with
  | zero =>
    have : 0 < 2^k := Nat.pow_pos (by omega)
    exact iff_of_false (by exact id) (by omega)
  | succ n ih =>
    rw [latched,ih]
    by_cases early : n+1 ≤ 2^k
    · rw [firstHit k i large early]; omega
    · exact iff_of_true (.inl (by omega)) (by omega)

-- Channel 1 at level zero, then 1,2,4,8,... at successive refinements.
def channel : Nat → Nat
  | 0 => 1
  | k+1 => 2^k

theorem enough (k : Nat) : 2^k < dial (channel k) := by
  cases k with
  | zero => decide
  | succ k => simp [channel,dial,Nat.pow_succ,Nat.mul_comm]

theorem consistent (k n : Nat) :
    latched (k+1) (channel (k+1)) (2*n) ↔ latched k (channel k) n := by
  rw [permanent _ _ (enough _),permanent _ _ (enough _),Nat.pow_succ]; omega

-- An already available phase in the complete bank creates the trigger.
-- A finite fixed set of channels still gives a periodic driver on each grid.
theorem repeatsOn (L : List Nat) :
    ∃ P, 0 < P ∧ ∀ k n, ∀ i ∈ L,
      sync (move dial k (n+P) bank) (move dial k n bank) i := by
  obtain ⟨P,o,h⟩ := common dial (by intro i; unfold dial; omega) L
  refine ⟨P,by omega,?_⟩
  intro k n i hi t
  obtain ⟨j,e⟩ := h i hi
  unfold move bank offset
  rw [Nat.add_mul,← Nat.add_assoc,e,Nat.mul_assoc,Nat.add_mul_mod_self_left]

-- Allow the detector the full histories of its chosen channels, and
-- even a different transition table at every resolution.
def fixedDetector (L : List Nat) (M : Nat) :=
  ∀ k, ∃ mem : Nat → Nat, (∀ n, mem n < M) ∧ ∀ i j,
    (∀ a ∈ L, sync (move dial k i bank) (move dial k j bank) a) →
    mem i = mem j → ((2^k ≤ i ↔ 2^k ≤ j) ∧ mem (i+1)=mem (j+1))

theorem noFixed (L : List Nat) (M : Nat) : ¬ fixedDetector L M := by
  intro h
  obtain ⟨P,pos,period⟩ := repeatsOn L
  apply finiteLimit (M:=M) pos
  intro k
  obtain ⟨mem,bound,det⟩ := h k
  refine ⟨mem,bound,?_⟩
  intro i j eq
  apply det i j
  intro a ha t
  let read := fun n => move dial k n bank t a
  have same (n r : Nat) : read (n+r*P)=read n := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Nat.succ_mul,← Nat.add_assoc]
      exact (period k (n+r*P) a ha t).trans ih
  obtain ⟨s,r,e⟩ := Nat.mod_eq_mod_iff.mp eq
  exact (same i s).symm.trans ((congrArg read e).trans (same j r))

end DeepThought.ClockLatch
