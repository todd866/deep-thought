import MatchedDelay
namespace DeepThought.ClockEcho
open DeepThought.TritRelay DeepThought.RelayStream DeepThought.MatchedDelay DeepThought.TwoMarks
open scoped Fin.CommRing

-- Last index n. Phase setting for an independently evolving prefix of length i+1.
def lag (n i : ℕ) := 2*(n-i)
def seed (n i : ℕ) := L i * lag n i - lag n i
def shadow (n i t : ℕ) := fromZero i (seed n i + t)

theorem repeat_cell (i t j : ℕ) : fromZero i (t + L i * j) = fromZero i t := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, ← ih]
    unfold fromZero
    rw [← Nat.add_assoc, (orbit i).1]

theorem replay (n i t : ℕ) : shadow n i (t + lag n i) = fromZero i t := by
  have e : 0 < L i := by unfold L; positivity
  have b := Nat.mul_le_mul_right (lag n i) e
  rw [shadow, seed, show L i * lag n i - lag n i + (t + lag n i) =
      t + L i * lag n i by omega, repeat_cell]

-- Cell i sees the message on the outward leg at t+i, and on return at t+2n-i.
def echo (n t : ℕ) : List Digit :=
  (List.ofFn fun i : Fin (n+1) => code i (shadow n i (t+2*n-i.val))).reverse

theorem schedule (n t : ℕ) : echo n t = (scan fromZero n t).reverse := by
  unfold echo scan
  congr 1
  apply congrArg List.ofFn
  funext i
  rw [show t+2*n-i.val = t+i.val + lag n i.val by unfold lag; omega, replay]

abbrev Dial (n : ℕ) := Fin (2*(n+1)+1)

def forward {n : ℕ} (v : Dial n) (w : List Digit) : Dial n :=
  w.foldl (fun a x => a + (x.val : Dial n)) v

def backward {n : ℕ} (v : Dial n) (w : List Digit) : Dial n :=
  w.foldl (fun a x => a - (x.val : Dial n)) v

theorem sum_forward {n : ℕ} (v : Dial n) (w : List Digit) :
    forward v w = v + dial (n+1) w := by
  induction w generalizing v with
  | nil => simp [forward,dial,weight]
  | cons a w ih =>
    change forward (v + (a.val : Dial n)) w = _
    rw [ih, add_assoc]
    simp [dial,weight]

theorem undo {n : ℕ} (v : Dial n) (w : List Digit) :
    backward (forward v w) w.reverse = v := by
  induction w generalizing v with
  | nil => rfl
  | cons a w ih =>
    change backward (forward (v + (a.val : Dial n)) w) (a::w).reverse = v
    rw [List.reverse_cons]
    unfold backward at *
    rw [List.foldl_append, ih]
    simp

theorem clean (n t : ℕ) (v : Dial n) :
    backward (forward v (scan fromZero n t)) (echo n t) = v := by
  rw [schedule, undo]

-- No automatic cleaning of a dirty input. The circuit preserves the initial offset.
theorem distinct (n t : ℕ) (u v : Dial n) :
    forward u (scan fromZero n t) = forward v (scan fromZero n t) ↔ u = v := by
  simp [sum_forward]

theorem reports (n t : ℕ) :
    let v := (forward (0 : Dial n) (scan fromZero n t)).val
    (v = 0 ↔ ∀ i, i ≤ n → fromZero i t = 0) ∧
    (v = 2*(n+1) ↔ ∀ i, i ≤ n → fromZero i t = 1) := by
  simp only [sum_forward, zero_add]
  exact read_marks _ (fun i j => (local_rule i j).2) n t

-- One stream of messages, a fresh launch at every tick. Slots repeat after 2n hops.
theorem slots (n : ℕ) (_hn : 0 < n) (t : ℕ) :
    (t+2*n) % (2*n) = t % (2*n) ∧
    ∀ j, 0 < j → j < 2*n → (t+j) % (2*n) ≠ t % (2*n) := by
  refine ⟨Nat.add_mod_right _ _, ?_⟩
  intro j hj lt e
  have h : Nat.ModEq (2*n) (t+j) (t+0) := by simpa [Nat.ModEq] using e
  have a : Nat.ModEq (2*n) j 0 := Nat.ModEq.add_left_cancel' t h
  unfold Nat.ModEq at a
  rw [Nat.mod_eq_of_lt lt, Nat.zero_mod] at a
  omega

theorem overhead (n : ℕ) :
    2 * (∑ i ∈ Finset.range n, (i+1)) = n*(n+1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; ring

-- Two output bits in a separate register. A mark toggles its corresponding bit.
abbrev Register := Bool × Bool

def flags (n : ℕ) (v : Dial n) : Register :=
  (decide (v.val = 0), decide (v.val = 2*(n+1)))

def toggle (r m : Register) : Register := (r.1 ^^ m.1, r.2 ^^ m.2)

theorem twice (r m : Register) : toggle (toggle r m) m = r := by
  rcases r with ⟨a,b⟩
  rcases m with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

def trip (n t : ℕ) (s : Dial n × Register) : Dial n × Register :=
  let v := forward s.1 (scan fromZero n t)
  (backward v (echo n t), toggle s.2 (flags n v))

theorem transfer (n t : ℕ) (v : Dial n) (r : Register) :
    trip n t (v,r) =
      (v, toggle r (flags n (forward v (scan fromZero n t)))) := by
  simp only [trip, clean]

theorem reversible (n t : ℕ) : Function.Involutive (trip n t) := by
  rintro ⟨v,r⟩
  rw [transfer, transfer, twice]

theorem retained (n t : ℕ) :
    let s := trip n t (0,(false,false))
    s.1 = 0 ∧ (s.2.1 = true ↔ ∀ i, i ≤ n → fromZero i t = 0) ∧
      (s.2.2 = true ↔ ∀ i, i ≤ n → fromZero i t = 1) := by
  simp only [transfer, toggle, flags, Bool.false_xor, decide_eq_true_eq, true_and]
  exact reports n t

end DeepThought.ClockEcho
