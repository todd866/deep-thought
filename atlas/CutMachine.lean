import Mathlib

namespace DeepThought.CutMachine
open Function

variable {C : Type} [DecidableEq C]

-- Reduced words. The first letter is the colour of the edge to the
-- shorter word. The origin chooses an address, never a special rule.
def reduced : List C → Prop
  | [] => True
  | [_] => True
  | a::b::l => a ≠ b ∧ reduced (b::l)

def move (c : C) : List C → List C
  | [] => [c]
  | a::l => if c = a then l else c::a::l

def edge (c : C) : List C → List C
  | [] => [c]
  | a::l => if c = a then a::l else c::a::l

theorem legal (c : C) (v : List C) (h : reduced v) : reduced (move c v) := by
  cases v with
  | nil => trivial
  | cons a v =>
    by_cases e : c = a
    · simp only [move,ite_eq_left e]
      cases v with
      | nil => trivial
      | cons b l => exact h.2
    · simp only [move,ite_eq_right e]
      exact ⟨e,h⟩

theorem back (c : C) (v : List C) (h : reduced v) :
    move c (move c v) = v ∧ edge c (move c v) = edge c v := by
  cases v with
  | nil => simp [edge,move]
  | cons a v =>
    by_cases e : c = a
    · subst c
      cases v with
      | nil => simp [edge,move]
      | cons b l => simp [edge,move,show a ≠ b from h.1]
    · simp [edge,move,e]

abbrev Tape (A : Type) := ℤ → A
abbrev Lamps (A : Type) := List A → Bool

structure World (A : Type) where
  site : List A
  good : reduced site
  lamp : Lamps A
  head : Bool
  tape : Tape (A × Bool)

def here (s : World C) := edge (s.tape 0).1 s.site

def mirror (s : World C) : World C :=
  { s with tape := fun i => s.tape (-1 - i) }

def step (s : World C) : World C :=
  let c := (s.tape 0).1
  let x := (s.tape 0).2
  let y := s.lamp (here s)
  ⟨move c s.site, legal _ _ s.good, update s.lamp (here s) x,
    xor s.head (x && y), fun i => if i = -1 then (c,y) else s.tape (i+1)⟩

omit [DecidableEq C] in
theorem reflect (s : World C) : mirror (mirror s) = s := by
  simp [mirror]

theorem incoming (s : World C) : (mirror (step s)).tape 0 =
    ((s.tape 0).1, s.lamp (here s)) := by simp [mirror, step]

theorem same_edge (s : World C) : here (mirror (step s)) = here s := by
  unfold here
  rw [incoming]
  exact (back _ _ s.good).2

theorem written (s : World C) : (step s).lamp (here s) = (s.tape 0).2 := by
  simp [step]

theorem head_gate (s : World C) : (step s).head =
    xor s.head ((s.tape 0).2 && s.lamp (here s)) := rfl

theorem rewind (s : World C) : step (mirror (step s)) = mirror s := by
  have t : (step (mirror (step s))).tape = (mirror s).tape := by
    funext i
    by_cases e : i = -1
    · subst i
      simp only [step,mirror]
      simp [here, (back (s.tape 0).1 s.site s.good).2]
    · have ne : -1 - (i+1) ≠ -1 := by omega
      simp only [step,mirror,ite_eq_right e,ite_eq_right ne]
      congr 1
      omega
  have u : (step (mirror (step s))).site = s.site := by
    change move ((mirror (step s)).tape 0).1 (step s).site = _
    rw [incoming]
    exact (back _ _ s.good).1
  have v : (step (mirror (step s))).lamp = s.lamp := by
    change update (step s).lamp (here (mirror (step s))) ((mirror (step s)).tape 0).2 = _
    rw [same_edge,incoming]
    simp [step]
  have w : (step (mirror (step s))).head = s.head := by
    rw [head_gate, incoming,same_edge]
    change xor (step s).head (s.lamp (here s) && (step s).lamp (here s)) = _
    rw [written,head_gate,Bool.and_comm]
    simp
  exact World.extensional s u v w t
where
  World.extensional (s : World C) {x : World C} (a : x.site = s.site)
      (b : x.lamp = s.lamp) (c : x.head = s.head) (d : x.tape = (mirror s).tape) :
      x = mirror s := by
    cases x
    cases s
    simp_all [mirror]

def dynamics : Equiv.Perm (World C) where
  toFun := step
  invFun s := mirror (step (mirror s))
  left_inv s := by simp only [rewind,reflect]
  right_inv s := by simp only [rewind,reflect]

theorem old_colour (s : World C) (i : ℕ) :
    ((step s).tape i) = s.tape (i+1) := by
  have h : (i : ℤ) ≠ -1 := by omega
  simp [step,h]

-- A return can overwrite a bit. At an edge crossed only once the
-- value after its crossing survives through every later observation.
theorem held (s : World C) (e : List C) (n : ℕ)
    (miss : ∀ i < n, here (step^[i] s) ≠ e) :
    (step^[n] s).lamp e = s.lamp e := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply']
    change update _ _ _ e = _
    rw [update_of_ne (Ne.symm (miss n (by omega)))]
    exact ih (fun i h => miss i (by omega))

theorem permanent (s : World C)
    (miss : ∀ i : ℕ, here (step^[i] (step s)) ≠ here s) (n : ℕ) :
    (step^[n+1] s).lamp (here s) = (s.tape 0).2 := by
  rw [iterate_succ_apply,held _ _ _ (fun i _ => miss i),written]


theorem feed (s : World C) (n i : ℕ) :
    (step^[n] s).tape i = s.tape ((i : ℤ) + n) := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply',old_colour,← Nat.cast_succ,ih]
    congr 1
    omega

theorem path_step (s : World C) (n : ℕ) :
    (step^[n+1] s).site = move (s.tape n).1 (step^[n] s).site := by
  rw [iterate_succ_apply']
  change move ((step^[n] s).tape 0).1 _ = _
  simpa using congrArg (fun z : C × Bool => move z.1 (step^[n] s).site) (feed s n 0)

-- Link a no-return condition at a reference vertex to a permanent
-- record. Any edge of length one connects directly to the origin.
theorem away (c : C) (v : List C) (h : v ≠ []) (k : move c v ≠ []) (a : C) :
    edge c v ≠ [a] := by
  cases v with
  | nil => contradiction
  | cons i l =>
    by_cases e : c = i
    · cases l with
      | nil => simp [move,e] at k
      | cons j l => simp [edge,e]
    · simp [edge,e]

theorem never_back (s : World C) (origin : s.site = [])
    (avoid : ∀ n : ℕ, (step^[n+1] s).site ≠ []) (n : ℕ) :
    (step^[n+1] s).lamp [(s.tape 0).1] = (s.tape 0).2 := by
  have e : here s = [(s.tape 0).1] := by rw [here,origin,edge]
  rw [← e]
  apply permanent
  intro i
  rw [e,← iterate_succ_apply]
  apply away _ _ (avoid i)
  exact (show (step (step^[i+1] s)).site ≠ [] by simpa only [iterate_succ_apply' step (i+1)] using avoid (i+1))

-- The old lamp is a control as well as a payload. This is the parity
-- of the bitwise intersections of the incoming and outgoing data.
def computation (s : World C) : ℕ → Bool
  | 0 => false
  | n+1 => xor (computation s n)
      ((s.tape n).2 && (step^[n] s).lamp (here (step^[n] s)))

theorem computed (s : World C) (n : ℕ) :
    (step^[n] s).head = xor s.head (computation s n) := by
  induction n with
  | zero => simp [computation]
  | succ n ih =>
    have t : (step^[n] s).tape 0 = s.tape n := by simpa using feed s n 0
    rw [iterate_succ_apply',head_gate,t,ih,computation,Bool.xor_assoc]

end DeepThought.CutMachine
