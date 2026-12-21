import RecordFeedback
namespace DeepThought.FeedbackLoop
open DeepThought.RecordFeedback

variable {X V : Type} (F : X → X) (obs : X → V) (err : X → Bool)

/-- Formal reverse edges impose the same XOR constraint, even if the
driver cannot physically traverse the edge backwards. -/
inductive Walk : V → V → Bool → Prop
  | nil (v : V) : Walk v v false
  | edge (x : X) : Walk (obs x) (obs (F x)) (err x)
  | rev {v w b} : Walk v w b → Walk w v b
  | join {v w u b c} : Walk v w b → Walk w u c → Walk v u (b ^^ c)

def Tracks (r : V → Bool) := ∀ x, r (obs (F x)) = (r (obs x) ^^ err x)

theorem transport {r : V → Bool} (h : Tracks F obs err r)
    {v w b} (p : Walk F obs err v w b) : r w = (r v ^^ b) := by
  induction p with
  | nil => simp
  | edge x => exact h x
  | rev _ ih => rw [ih]; simp
  | join _ _ i j => rw [j,i,Bool.xor_assoc]

def connected (v w : V) := ∃ b, Walk F obs err v w b

private theorem chooseSame {p q : V → Prop} (h : p = q) (a : ∃ x, p x) (b : ∃ x, q x) :
    Classical.choose a = Classical.choose b := by subst q; rfl

theorem criterion : (∃ r, Tracks F obs err r) ↔
    ∀ v, ¬ Walk F obs err v v true := by
  classical
  constructor
  · rintro ⟨r,h⟩ v p
    have bad := transport F obs err h p
    cases a : r v <;> simp [a] at bad
  intro clean
  let base (v : V) := Classical.choose
    (show ∃ w, connected F obs err w v from ⟨v,false,.nil v⟩)
  have path (v : V) : connected F obs err (base v) v :=
    Classical.choose_spec (show ∃ w, connected F obs err w v from ⟨v,false,.nil v⟩)
  let r (v : V) := Classical.choose (path v)
  have pr (v : V) : Walk F obs err (base v) v (r v) := Classical.choose_spec (path v)
  refine ⟨r, fun x => ?_⟩
  have same : (fun w => connected F obs err w (obs x)) =
      (fun w => connected F obs err w (obs (F x))) := by
    funext w
    apply propext
    constructor
    · rintro ⟨b,p⟩
      exact ⟨_,.join p (.edge x)⟩
    · rintro ⟨b,p⟩
      exact ⟨_,.join p (.rev (.edge x))⟩
  have eq : base (obs x) = base (obs (F x)) := by
    unfold base
    exact chooseSame same _ _
  have a := pr (obs x)
  rw [eq] at a
  have loop := (a.join (.edge x)).join (pr (obs (F x))).rev
  by_contra bad
  have bit : ((r (obs x) ^^ err x) ^^ r (obs (F x))) = true := by
    revert bad
    cases r (obs x) <;> cases err x <;> cases r (obs (F x)) <;> decide
  rw [bit] at loop
  exact clean _ loop

theorem follows (rule : X → Bool) (b : X → Bool) :
    (∃ r : V → Bool, ∀ x, (correct (write rule (x,b x,r (obs x)))).2.2 = r (obs (F x))) ↔
      ∀ v, ¬ Walk F obs (fun x => b x ^^ rule x) v v true := by
  rw [← criterion]
  simp only [transfer, Tracks, eq_comm]

/-- On one connected driver all consistent memories differ only by polarity. -/
theorem polarity (conn : ∀ x y, connected F id err x y)
    (r s : X → Bool) (hr : Tracks F id err r) (hs : Tracks F id err s)
    (x y : X) : (r x = r y ↔ s x = s y) := by
  obtain ⟨b,p⟩ := conn x y
  rw [transport F id err hr p,transport F id err hs p]
  cases b <;> cases r x <;> cases s x <;> decide

theorem refined (r : X → Bool) (hr : Tracks F id err r) :
    Tracks F (fun x => (obs x,r x)) err Prod.snd := hr

/-- Every successful refinement separates all pairs separated by (obs,r). -/
theorem coarsest (conn : ∀ x y, connected F id err x y)
    (r : X → Bool) (hr : Tracks F id err r)
    {W : Type} (fine : X → W) (forget : W → V) (hf : ∀ x, forget (fine x) = obs x)
    (s : W → Bool) (hs : Tracks F fine err s) (x y : X) (eq : fine x = fine y) :
    (obs x,r x) = (obs y,r y) := by
  have h : Tracks F id err (s ∘ fine) := hs
  exact Prod.ext ((hf x).symm.trans ((congrArg forget eq).trans (hf y)))
    ((polarity F err conn r (s ∘ fine) hr h x y).mpr (congrArg s eq))

/-- A reversible four-cycle. Its two apparent phases conceal opposite memories. -/
def turn : Equiv.Perm (Bool × Bool) where
  toFun x := (x.2,!x.1)
  invFun x := (!x.2,x.1)
  left_inv := by rintro ⟨a,b⟩; simp
  right_inv := by rintro ⟨a,b⟩; simp

def phase (x : Bool × Bool) := x.1 ^^ x.2

theorem fullMemory : Tracks turn id phase Prod.fst := by
  rintro ⟨a,b⟩
  cases a <;> cases b <;> rfl

theorem hiddenMemory : ¬ ∃ r, Tracks turn phase phase r := by
  rintro ⟨r,h⟩
  have a := h (false,false)
  have b := h (false,true)
  change r true = (r false ^^ false) at a
  change r false = (r true ^^ true) at b
  rw [a] at b
  cases e : r false <;> simp [e] at b

theorem sameHistory (n : ℕ) :
    phase (turn^[n] (false,false)) = phase (turn^[n] (true,true)) ∧
    (turn^[n] (false,false)).1 ≠ (turn^[n] (true,true)).1 := by
  have h (x : Bool × Bool) :
      turn^[n] (!x.1,!x.2) = (!((turn^[n] x).1),!((turn^[n] x).2)) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply']; rfl
  have a := h (false,false)
  change turn^[n] (true,true) = _ at a
  rw [a]
  generalize turn^[n] (false,false) = z
  rcases z with ⟨u,v⟩
  cases u <;> cases v <;> decide
end DeepThought.FeedbackLoop
