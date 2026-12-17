import Init

namespace DeepThought.ObserverCoupling

-- The observer sees a reading, chooses a drive and updates private memory.
def interact {S M O A : Type} (read : S → O) (step : S → A → S)
    (act : M → O → A) (update : M → O → M) : Nat → S → M → List O × M
  | 0, _, m => ([], m)
  | n+1, s, m =>
    let o := read s
    let r := interact read step act update n (step s (act m o)) (update m o)
    (o :: r.1, r.2)

theorem indistinguishable {S T M O A : Type} (r : S → O) (u : T → O)
    (f : S → A → S) (g : T → A → T) (act : M → O → A) (update : M → O → M)
    (R : S → T → Prop) (same : ∀ s t, R s t → r s = u t)
    (closed : ∀ s t a, R s t → R (f s a) (g t a))
    (n : Nat) (s : S) (t : T) (m : M) (h : R s t) :
    interact r f act update n s m = interact u g act update n t m := by
  induction n generalizing s t m with
  | zero => rfl
  | succ n ih =>
    simp only [interact, same s t h, ih _ _ _ (closed s t (act m (u t)) h)]

-- Public alternating signal and a hidden bit with a fixed or toggling mode.
def step (mode : Bool) (s : Bool × Bool) (drive : Bool) : Bool × Bool :=
  (xor (!s.1) (drive && s.2), xor s.2 mode)

def undo (mode : Bool) (s : Bool × Bool) (drive : Bool) : Bool × Bool :=
  let old := xor s.2 mode
  (!(xor s.1 (drive && old)), old)

theorem reversible (mode drive : Bool) (s : Bool × Bool) :
    undo mode (step mode s drive) drive = s ∧
    step mode (undo mode s drive) drive = s := by
  obtain ⟨a,b⟩ := s
  cases mode <;> cases drive <;> cases a <;> cases b <;> decide

theorem passive (m n : Bool) (s t : Bool × Bool) (h : s.1 = t.1) :
    (step m s false).1 = (step n t false).1 := by simp [step,h]

theorem echo (mode : Bool) (s : Bool × Bool) :
    xor s.1 (step mode (step mode s true) true).1 = mode := by
  obtain ⟨a,b⟩ := s
  cases mode <;> cases a <;> cases b <;> decide

-- A known response opportunity, unlike a missing sample, can record silence.
def timed (mode : Bool) : List (Option Unit) :=
  if mode then [none, some (), some ()] else [some (), none, some ()]

theorem omission :
    (timed true).filterMap id = (timed false).filterMap id ∧
    (timed true).length = (timed false).length ∧
    (timed true).head? ≠ (timed false).head? := by decide

end DeepThought.ObserverCoupling
