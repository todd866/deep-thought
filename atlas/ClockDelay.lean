import Mathlib

namespace DeepThought.ClockDelay

-- The recent four digits control the next observation. The other four
-- allow the same physical queue to test delays from zero to four writes.
structure Tape where
  a : Bool
  b : Bool
  c : Bool
  d : Bool
  e : Bool
  f : Bool
  g : Bool
  h : Bool
deriving DecidableEq

def put (q : Tape) (v : Bool) : Tape := ⟨v,q.a,q.b,q.c,q.d,q.e,q.f,q.g⟩
def pop (q : Tape) (v : Bool) : Tape := ⟨q.b,q.c,q.d,q.e,q.f,q.g,q.h,v⟩

-- On a like-colour proposal store the discarded digit in the colour
-- field of the outgoing proposal. Leave an unlike proposal untouched.
abbrev Tag (L U : Type) := (Bool × L) ⊕ U

def write {L U : Type} : Tape × Tag L U → Tape × Tag L U
  | (q,.inl (v,i)) => (put q v, .inl (q.h,i))
  | (q,.inr j) => (q, .inr j)

def undo {L U : Type} : Tape × Tag L U → Tape × Tag L U
  | (q,.inl (v,i)) => (pop q v, .inl (q.a,i))
  | (q,.inr j) => (q, .inr j)

theorem undo_write {L U : Type} (s : Tape × Tag L U) : undo (write s) = s := by
  rcases s with ⟨q,⟨v,i⟩ | j⟩ <;> rfl

theorem write_undo {L U : Type} (s : Tape × Tag L U) : write (undo s) = s := by
  rcases s with ⟨q,⟨v,i⟩ | j⟩ <;> rfl

def store (L U : Type) : Equiv.Perm (Tape × Tag L U) :=
  ⟨write,undo,undo_write,write_undo⟩

-- The wiring after the comparison specifies a bijection from physical
-- proposals to the two sets of 28 labels and the set of 64 other labels.
def storeAt {A L U : Type} (code : A ≃ Tag L U) : Equiv.Perm (Tape × A) :=
  let e := Equiv.prodCongr (Equiv.refl Tape) code
  (e.trans (store L U)).trans e.symm

theorem store_like {A L U : Type} (code : A ≃ Tag L U) (q : Tape) (p : A)
    (v : Bool) (i : L) (ok : code p = .inl (v,i)) :
    storeAt code (q,p) = (put q v,code.symm (.inl (q.h,i))) := by
  simp [storeAt,store,ok,write]

theorem store_unlike {A L U : Type} (code : A ≃ Tag L U) (q : Tape) (p : A)
    (j : U) (ok : code p = .inr j) : storeAt code (q,p) = (q,p) := by
  have h := congrArg code.symm ok
  simp at h
  simp [storeAt,store,ok,write,← h]

-- The comparison retains the proposal. On an accepted move it exchanges
-- the two outputs evaluated at the endpoints. On a rejection it holds.
def common (a b : Bool) := if a = b then some a else none

theorem common_invariant (a b accept : Bool) :
    common (if accept then b else a) (if accept then a else b) = common a b := by
  cases a <;> cases b <;> cases accept <;> rfl

theorem flushed (q : Tape) (a b c d e f g h : Bool) :
    [h,g,f,e,d,c,b,a].foldl put q = ⟨a,b,c,d,e,f,g,h⟩ := by rfl

-- General overlap criterion. Ages are counted in writes with age zero newest.
abbrev Stream := ℕ → Bool

def high (n : ℕ) (x : Stream) : Prop := ∀ i < n, x i = true

def tap (d i : ℕ) (x : Stream) : Bool := !(x (d+i))

theorem tap_protected (n d i : ℕ) :
    (∀ x : Stream, high n x → tap d i x = false) ↔ d+i < n := by
  constructor
  · intro guard
    by_contra! h
    let x : Stream := fun j => decide (j < n)
    have h1 : high n x := by intro j hj; simp [x,hj]
    have h2 := guard x h1
    simp [tap,x,Nat.not_lt.mpr h] at h2
  · intro h x hx
    simp [tap,hx _ h]

def invParity (d : ℕ) (x : Stream) : Bool :=
  !(x d ^^ x (d+1) ^^ x (d+2) ^^ x (d+3))

theorem parity_protected (d : ℕ) :
    (∀ x : Stream, (∀ i < 4, x i = false) → invParity d x = true) ↔ d = 0 := by
  constructor
  · intro guard
    by_contra h
    let x : Stream := fun j => decide (j = d+3)
    have h0 : ∀ i < 4, x i = false := by
      intro i hi
      simp [x, show i ≠ d+3 by omega]
    have h1 := guard x h0
    simp [invParity,x] at h1
  · rintro rfl x hx
    simp [invParity,hx 0 (by decide),hx 1 (by decide),hx 2 (by decide),hx 3 (by decide)]

theorem last_tap (i : Fin 4) :
    (∀ x : Stream, high 4 x → tap 3 i.val x = false) ↔ i.val = 0 := by
  rw [tap_protected]; omega

-- First read the intact tape to choose a reversible comparison. The writer
-- then depends on the updated machine, including its updated wiring.
section Device
variable {A B L U : Type}
variable (compare : Tape → Equiv.Perm (B × A)) (label : B → A ≃ Tag L U)

def encounter (s : B × Tape × A) : B × Tape × A :=
  let p := compare s.2.1 (s.1,s.2.2)
  (p.1,storeAt (label p.1) (s.2.1,p.2))

def rewind (s : B × Tape × A) : B × Tape × A :=
  let p := (storeAt (label s.1)).symm s.2
  let x := (compare p.1).symm (s.1,p.2)
  (x.1,p.1,x.2)

theorem rewind_encounter (s : B × Tape × A) :
    rewind compare label (encounter compare label s) = s := by
  simp [rewind,encounter]

theorem encounter_rewind (s : B × Tape × A) :
    encounter compare label (rewind compare label s) = s := by
  simp [rewind,encounter]

end Device

-- The unique protected tap at delay three reads the fourth most recent
-- event. Its complement cancels that event in the preparation count.
def digit (v : Bool) : ℕ := if v then 1 else 0

def loadAtThree (q : Tape) : ℕ :=
  digit q.a + digit q.b + digit q.c + digit q.d + digit (!q.d)

theorem cancellation (q : Tape) :
    loadAtThree q = 1 + digit q.a + digit q.b + digit q.c := by
  unfold loadAtThree digit
  cases q.d <;> simp <;> omega

theorem order_matters (q : Tape) :
    loadAtThree ([true,false,false,false].foldl put q) = 1 ∧
    loadAtThree ([false,false,false,true].foldl put q) = 2 := by
  exact ⟨rfl,rfl⟩

inductive Vote | accept | reject | openChoice

def pessimistic (a : Vote) (here there : ℕ) : ℕ :=
  match a with
  | .accept => there
  | .reject => here
  | .openChoice => min here there

def allowed (a : Vote) (keep : Bool) : Prop :=
  match a with
  | .accept => keep = true
  | .reject => keep = false
  | .openChoice => True

theorem continuation (a : Vote) (keep : Bool) (ok : allowed a keep)
    (here there : ℕ) :
    pessimistic a here there ≤ if keep then there else here := by
  cases a <;> cases keep <;> simp_all [pessimistic,allowed]

def backup (writeZero writeOne here : ℕ) (there : Fin 64 → ℕ) (a : Fin 64 → Vote) :=
  (28 * (writeZero + writeOne) + ∑ i, pessimistic (a i) here (there i)) / 120

theorem backup_bound (writeZero writeOne here : ℕ) (there : Fin 64 → ℕ) (a : Fin 64 → Vote)
    (useSwap : Fin 64 → Bool) (ok : ∀ i, allowed (a i) (useSwap i)) :
    120 * backup writeZero writeOne here there a ≤ 28 * (writeZero + writeOne) +
      ∑ i, (if useSwap i then there i else here) := by
  unfold backup
  have := Nat.div_mul_le_self (28 * (writeZero + writeOne) + ∑ i, pessimistic (a i) here (there i)) 120
  rw [Nat.mul_comm]
  exact this.trans (Nat.add_le_add_left (Finset.sum_le_sum (fun i _ =>
    continuation (a i) (useSwap i) (ok i) here (there i))) _)


-- Couple different machines by a common pair of output addresses.
-- Either orientation represents the same unordered proposal. Decisions
-- and the two pre-encounter wirings may differ.
section Coupling
variable {A : Type}

def event (colour : A → Bool) (wiring : Equiv.Perm A) (accept : Bool) (u v : A) :=
  let i := wiring.symm u
  let j := wiring.symm v
  common (colour (wiring (if accept then j else i)))
         (colour (wiring (if accept then i else j)))

theorem output_event (colour : A → Bool) (wiring : Equiv.Perm A) (accept : Bool) (u v : A) :
    event colour wiring accept u v = common (colour u) (colour v) := by
  cases accept
  · simp [event]
  · have h := common_invariant (colour u) (colour v) true
    simpa [event] using h

def record (q : Tape) : Option Bool → Tape
  | none => q
  | some b => put q b

def nextQueue (colour : A → Bool) (wiring : ℕ → Equiv.Perm A)
    (accept : ℕ → Bool) (u v : ℕ → A) (q : Tape) : ℕ → Tape
  | 0 => q
  | n+1 => record (nextQueue colour wiring accept u v q n)
      (event colour (wiring n) (accept n) (u n) (v n))

theorem identical_record (colour : A → Bool) (left right : ℕ → Equiv.Perm A)
    (a b : ℕ → Bool) (u v : ℕ → A) (q : Tape) (n : ℕ) :
    nextQueue colour left a u v q n = nextQueue colour right b u v q n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [nextQueue,nextQueue,output_event,output_event,ih]

end Coupling

-- Numerical implications of the separate finite enumeration.
def err : ℚ := 1/2^90 + 32000000/2^128

theorem block_min : (27693:ℚ)/30000000 > 1/1100 := by norm_num

theorem first_two :
    (561220:ℚ)/30000000 - 500*err > 18/1000 ∧
    (1668927:ℚ)/30000000 - 500*err > 55/1000 := by decide +kernel

theorem no_hit : (1099/1100:ℚ)^1100 < 3/8 := by decide +kernel

theorem retention :
    let H : ℚ := 10^9
    (3/8)^40 + (22000000+H)*err + H/2^96 + 16*H*(113/120)^1024 <
      1/10^15 := by decide +kernel

-- Failure to refresh in 20 proposals is the sum of the first eight
-- binomial terms, with success probability 7/15.
theorem refresh :
    4 * (8^20 + 20 * 7 * 8^19 + 190 * 7^2 * 8^18 + 1140 * 7^3 * 8^17 +
         4845 * 7^4 * 8^16 + 15504 * 7^5 * 8^15 + 38760 * 7^6 * 8^14 +
         77520 * 7^7 * 8^13) < (15:ℕ)^20 := by decide +kernel

theorem exposure : (1:ℚ) - (3/4)*(1/160) + err < 219/220 := by decide +kernel

theorem loss : (219/220:ℚ)^220 < 3/8 ∧ (3/8:ℚ)^50 < 1/10^20 := by decide +kernel

-- At equal bath temperatures an unlike proposal is accepted with
-- probability at least one half, by exchanging the two scores.
theorem no_gradient : (1:ℚ) - 64/120 * (1/2) = 11/15 ∧
    (11/15:ℚ)^200 < 1/10^26 := by decide +kernel

-- With probability at least p of a decisive proposal in a frozen
-- comparison and error budget e, this is the bound on a full block
-- without change. The frozen experiment is unconditional on survival.
theorem frozen_bound (survive changed earlier later err' : ℚ)
    (sumOne : survive + changed = 1)
    (coupled : earlier + later ≤ changed + err')
    (exposed : 3/4 * (1/160) ≤ earlier + later)
    (tiny : err' ≤ err) : survive < 219/220 := by
  linarith [exposure]

theorem paired_loss : (3/8:ℚ)^50 + 231000*err < 1/10^21 := by decide +kernel

end DeepThought.ClockDelay
