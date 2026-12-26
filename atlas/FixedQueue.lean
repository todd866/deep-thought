import HiddenQueue

namespace DeepThought.FixedQueue
open HiddenQueue

-- Newest bit first. The final reply flips the top of the odd stack.
def encode : List Bool → List Bool
  | [] => [true]
  | b::bs => b :: tweak b (encode bs)

def payload (bs : List Bool) := tweak true (encode bs)

theorem invol (b : Bool) (s : List Bool) : tweak b (tweak b s) = s := by
  cases s <;> simp [tweak]

theorem size (b : Bool) (s : List Bool) : (tweak b s).length = s.length := by
  cases s <;> simp [tweak]

theorem width (bs : List Bool) : (encode bs).length = bs.length + 1 := by
  induction bs <;> simp_all [encode, size]

theorem occupied (bs : List Bool) : encode bs ≠ [] := by
  cases bs <;> simp [encode]

theorem toggle (b : Bool) (s : List Bool) (h : s ≠ []) :
    par (tweak b s) = (b ^^ par s) := by
  cases s with
  | nil => contradiction
  | cons a s => cases a <;> cases b <;> simp [par, tweak]

theorem even (bs : List Bool) : par (payload bs) = false := by
  have odd : par (encode bs) = true := by
    induction bs with
    | nil => rfl
    | cons b bs ih => rw [encode, par, toggle _ _ (occupied bs), ih]; cases b <;> rfl
  rw [payload, toggle _ _ (occupied bs), odd]; rfl

theorem unique : Function.Injective payload := by
  have inj : Function.Injective encode := by
    intro u v h
    have len := congrArg List.length h
    rw [width, width] at len
    induction u generalizing v with
    | nil => simpa using len
    | cons a u ih =>
      cases v with
      | nil => simp at len
      | cons b v =>
        rw [encode, encode] at h
        obtain ⟨rfl, eq⟩ := List.cons.inj h
        have e := congrArg (tweak a) eq
        rw [invol, invol] at e
        rw [ih e (by simpa using len)]
  intro u v h
  have eq := congrArg (tweak true) h
  simpa [payload, invol] using inj (show encode u = encode v by simpa [payload, invol] using eq)

theorem onto (k : ℕ) (s : List Bool) (len : s.length = k+1) (hp : par s = false) :
    ∃ bs, bs.length = k ∧ payload bs = s := by
  have odd (m : ℕ) (q : List Bool) (l : q.length = m+1) (p : par q = true) :
      ∃ bs, bs.length = m ∧ encode bs = q := by
    induction m generalizing q with
    | zero =>
      rcases q with _ | ⟨a, _ | ⟨b,t⟩⟩
      · simp at l
      · exact ⟨[], rfl, by cases a <;> simp_all [par, encode]⟩
      · simp at l
    | succ m ih =>
      cases q with
      | nil => simp at l
      | cons b q =>
        simp only [List.length_cons, Nat.succ.injEq] at l
        obtain ⟨bs, hl, he⟩ := ih (tweak b q) (by rw [size]; omega)
          (by rw [toggle _ _ (by intro h; simp [h] at l)]; exact p)
        exact ⟨b::bs, by simp [hl], by rw [encode, he, invol]⟩
  obtain ⟨bs, hl, he⟩ := odd k (tweak true s) (by rw [size, len])
    (by rw [toggle _ _ (by intro h; simp [h] at len), hp]; rfl)
  exact ⟨bs, hl, by rw [payload, he, invol]⟩

inductive Op | one | zero | reply deriving DecidableEq
open Op

def block : Bool → List Op
  | false => [one, zero, reply]
  | true => [zero, reply, one]

def script : List Bool → List Op
  | [] => [one]
  | b::bs => script bs ++ block b

def schedule (bs : List Bool) := script bs ++ [zero, reply]

-- The only reply allowed in this restricted machine echoes one with tag zero.
-- Pending queue order is immaterial when removing any occurrence of one.
abbrev State := Nat × Nat × List Bool

def step (d : Nat) : State → Op → Option State
  | (z,o,s), one => if z+o < d then some (z,o+1,true::s) else none
  | (z,o,s), zero => if z+o < d then some (z+1,o,false::s) else none
  | (z,o+1,false::a::s), reply => some (z,o,(!a)::s)
  | _, reply => none

def run (d : Nat) (u : Option State) (ops : List Op) :=
  ops.foldl (fun x op => x.bind (fun y => step d y op)) u

theorem append_run (d : Nat) (u : Option State) (p q : List Op) :
    run d u (p ++ q) = run d (run d u p) q := by simp [run]

theorem segment (d z : Nat) (s : List Bool) (b : Bool) (hn : s ≠ []) (h : z+3 ≤ d) :
    run d (some (z,1,s)) (block b) = some (z+1,1,b :: tweak b s) := by
  cases s with
  | nil => contradiction
  | cons a s =>
    cases b <;> simp [run, block, step, tweak, show z+1 < d by omega,
      show z+2 < d by omega]

theorem prefix_run (d : Nat) (bs : List Bool) (h : bs.length+2 ≤ d) :
    run d (some (0,0,[])) (script bs) = some (bs.length,1,encode bs) := by
  induction bs with
  | nil => simp [script, run, step, encode, show 0 < d by omega]
  | cons b bs ih =>
    rw [List.length_cons] at h
    rw [script, append_run, ih (by omega), segment _ _ _ _ (occupied bs) (by omega)]
    rfl

theorem complete (d : Nat) (bs : List Bool) (h : bs.length+2 ≤ d) :
    run d (some (0,0,[])) (schedule bs) = some (bs.length+1,0,payload bs) := by
  rw [schedule, append_run, prefix_run d bs h, payload]
  have hn := occupied bs
  cases he : encode bs with
  | nil => contradiction
  | cons a s => simp [run, step, tweak, show bs.length+1 < d by omega]

theorem totals (bs : List Bool) :
    (schedule bs).length = 3*(bs.length+1) ∧
    ∀ op, (schedule bs).count op = bs.length+1 := by
  have aux : (script bs).length = 3*bs.length+1 ∧
      ∀ op, (script bs).count op = bs.length + if op = one then 1 else 0 := by
    induction bs with
    | nil => exact ⟨rfl, by intro op; cases op <;> decide⟩
    | cons b bs ih =>
      constructor
      · cases b <;> simp [script, block, ih.1] <;> omega
      · intro op
        rw [script, List.count_append, ih.2]
        have hb : (block b).count op = 1 := by cases b <;> cases op <;> decide
        rw [hb, List.length_cons]; omega
  constructor
  · simp [schedule, aux.1]; omega
  · intro op
    rw [schedule, List.count_append, aux.2]
    cases op <;> simp

-- Keep only the times at which replies occur, scanning backwards.
def timing (ops : List Op) := ops.reverse.map (fun op => decide (op = reply))

def readBlocks : List Bool → List Bool
  | _::b::_::rest => b :: readBlocks rest
  | _ => []

theorem timed (bs : List Bool) : readBlocks ((timing (schedule bs)).drop 2) = bs := by
  have aux : readBlocks (timing (script bs)) = bs := by
    induction bs with
    | nil => rfl
    | cons b bs ih =>
      unfold timing at *
      cases b <;> simpa [script, block, readBlocks] using ih
  unfold timing at *
  simpa [schedule] using aux

end DeepThought.FixedQueue
