import Std
namespace DeepThought.OpenAgency

-- No law selects an action. A plan resolves the available choices
-- contingent on observations, without inspecting future noise.
inductive Plan (A O : Type) : Nat → Type where
  | stop : Plan A O 0
  | act {n} (a : A) (next : O → Plan A O n) : Plan A O (n+1)

structure Device (S A O : Type) where
  step : A → Bool → S → S
  undo : A → Bool → S → S
  left : ∀ a b s, undo a b (step a b s) = s
  right : ∀ a b s, step a b (undo a b s) = s
  readout : A → Bool → S → O

abbrev Tape := Nat → Bool
def push (b : Bool) (t : Tape) : Tape
  | 0 => b
  | n+1 => t n
def tail (t : Tape) : Tape := fun n => t (n+1)
private theorem tapeId (t : Tape) : push (t 0) (tail t) = t := by
  funext n; cases n <;> rfl

structure World (S : Type) where
  state : S
  past : Tape
  future : Tape

variable {S A O : Type} {n : Nat} (D : Device S A O)
def forward (a : A) (w : World S) : World S :=
  ⟨D.step a (w.future 0) w.state, push (w.future 0) w.past, tail w.future⟩
def backward (a : A) (w : World S) : World S :=
  ⟨D.undo a (w.past 0) w.state, tail w.past, push (w.past 0) w.future⟩

theorem rewind (a : A) (w : World S) : backward D a (forward D a w) = w := by
  change World.mk (D.undo a (w.future 0) (D.step a (w.future 0) w.state)) w.past (push (w.future 0) (tail w.future)) = w
  rw [D.left,tapeId]

theorem replay (a : A) (w : World S) : forward D a (backward D a w) = w := by
  change World.mk (D.step a (w.past 0) (D.undo a (w.past 0) w.state)) (push (w.past 0) (tail w.past)) w.future = w
  rw [D.right,tapeId]

def run : {m : Nat} → Plan A O m → World S → List (A × O)
  | _, .stop, _ => []
  | _, .act a next, w =>
    let o := D.readout a (w.future 0) w.state
    (a,o) :: run (next o) (forward D a w)

-- Enumerate the 2^m equiprobable prefixes of one initially fixed tape.
def seeds : Nat → Tape → List Tape
  | 0, t => [t]
  | m+1, t => (seeds m t).map (push false) ++ (seeds m t).map (push true)

theorem mass (t : Tape) (m : Nat) : (seeds m t).length = 2^m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [seeds,ih,Nat.pow_succ,Nat.mul_two]

-- Fresh fair branching occurs after the current action is chosen.
def fresh : {m : Nat} → Plan A O m → S → List (List (A × O))
  | _, .stop, _ => [[]]
  | _, .act a next, s =>
    let branch := fun b =>
      let o := D.readout a b s
      (fresh (next o) (D.step a b s)).map (List.cons (a,o))
    branch false ++ branch true

def fixed (p : Plan A O n) (s : S) (past rest : Tape) :=
  (seeds n rest).map (fun t => run D p ⟨s,past,t⟩)

theorem sameLaw (p : Plan A O n) (s : S) (past rest : Tape) :
    fixed D p s past rest = fresh D p s := by
  induction p generalizing s past with
  | stop => rfl
  | @act m a next ih =>
    unfold fixed at *
    simp only [seeds,List.map_append,List.map_map,fresh]
    rw [← ih _ _ (push false past),← ih _ _ (push true past)]
    simp only [List.map_map]
    rfl

-- Preserve the full menu of possible laws. No probabilities on the menu.
theorem sameMenu (allowed : Plan A O n → Prop) (s : S) (past rest : Tape)
    (law : List (List (A × O))) :
    (∃ p, allowed p ∧ fixed D p s past rest = law) ↔
    (∃ p, allowed p ∧ fresh D p s = law) := by
  simp only [sameLaw]

-- Goal constrains the first component. The second remains open.
abbrev Pair := Bool × Bool
def permitted (goal : Bool) (a : Pair) : Prop := a.1 = goal
def signals : Device Bool Pair Pair where
  step a _ s := s ^^ (a.1 ^^ a.2)
  undo a _ s := s ^^ (a.1 ^^ a.2)
  left := by rintro ⟨x,y⟩ b s; cases x <;> cases y <;> cases s <;> rfl
  right := by rintro ⟨x,y⟩ b s; cases x <;> cases y <;> cases s <;> rfl
  readout a b s := (b, b ^^ (s ^^ (a.1 ^^ a.2)))

def relation (o : Pair) := o.1 ^^ o.2

-- The chosen relation also becomes the next state.
theorem retained (s b : Bool) (a : Pair) :
    relation (signals.readout a b s) = signals.step a b s := by
  obtain ⟨x,y⟩ := a
  cases x <;> cases y <;> cases s <;> cases b <;> rfl

-- Same full tape, same state, same goal. Neither action is ruled out.
theorem control (goal target : Bool) (w : World Bool) :
    ∃ a, permitted goal a ∧ ∀ b, relation (signals.readout a b w.state) = target ∧
      (forward signals a w).state = target := by
  refine ⟨(goal,goal ^^ (w.state ^^ target)),rfl,?_⟩
  intro b
  rw [retained]
  obtain ⟨s,p,t⟩ := w
  cases s <;> cases target <;> cases goal <;> exact ⟨rfl,rfl⟩

theorem alternatives (goal : Bool) (w : World Bool) :
    ∃ a a', permitted goal a ∧ permitted goal a' ∧
      (forward signals a w).state ≠ (forward signals a' w).state := by
  obtain ⟨a,ha,h⟩ := control goal false w
  obtain ⟨a',ha',h'⟩ := control goal true w
  exact ⟨a,a',ha,ha',by rw [(h false).2,(h' false).2]; decide⟩

-- Over a fair input, each individual output is balanced for every action.
theorem marginals (s : Bool) (a : Pair) :
    (signals.readout a false s).1 ≠ (signals.readout a true s).1 ∧
    (signals.readout a false s).2 ≠ (signals.readout a true s).2 := by
  obtain ⟨x,y⟩ := a
  cases x <;> cases y <;> cases s <;> decide

-- Extra intervention outside Plan: reset the full world and repeat.
def repeated (a : Pair) (w : World Bool) : Pair :=
  let back := backward signals a (forward signals a w)
  ((signals.readout a (w.future 0) w.state).1,
   (signals.readout a (back.future 0) back.state).1)

def twice (a : Pair) : Plan Pair Pair 2 := .act a (fun _ => .act a (fun _ => .stop))

def firstBits (record : List (Pair × Pair)) := record.map (fun p => p.2.1)

theorem resetTest (a : Pair) (w : World Bool) :
    (repeated a w).1 = (repeated a w).2 ∧
    (fresh signals (twice a) w.state).map firstBits =
      [[false,false],[false,true],[true,false],[true,true]] := by
  unfold repeated
  rw [rewind]
  exact ⟨rfl,rfl⟩

end DeepThought.OpenAgency
