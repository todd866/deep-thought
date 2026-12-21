import Std
namespace DeepThought.ControlReplay

abbrev Stream := Nat → Bool
abbrev Policy := (n : Nat) → (Fin n → Bool) → Bool

def act (p : Policy) (y : Stream) (n : Nat) := p n (fun i => y i.val)

def mix (m a h : Stream) : Stream := fun i => h i ^^ (m i && a i)

def run (m : Stream) (p : Policy) (h : Stream) (n : Nat) : Bool :=
  h n ^^ (m n && p n (fun i => run m p h i.val))
termination_by n
decreasing_by exact i.isLt

def recover (m : Stream) (p : Policy) (y : Stream) := mix m (act p y) y

private theorem cancel (x t : Bool) : ((x ^^ t) ^^ t) = x := by
  cases x <;> cases t <;> rfl

theorem undo (m : Stream) (p : Policy) (h : Stream) :
    recover m p (run m p h) = h := by
  funext n
  change (run m p h n ^^ (m n && act p (run m p h) n)) = h n
  rw [run]
  exact cancel _ _

theorem realise (m : Stream) (p : Policy) (y : Stream) :
    run m p (recover m p y) = y := by
  funext n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [run]
    have e : (fun i : Fin n => run m p (recover m p y) i.val) =
        (fun i : Fin n => y i.val) := funext fun i => ih i.val i.isLt
    rw [e]
    exact cancel _ _

theorem noDecoder (p : Policy) (guess : Stream → Stream → Stream) :
    ∃ m h : Stream, guess (act p (run m p h)) (run m p h) ≠ m := by
  let y : Stream := fun _ => false
  let m : Stream := fun i => !(guess (act p y) y i)
  refine ⟨m,recover m p y,?_⟩
  rw [realise]
  intro eq
  have bad := congrFun eq 0
  unfold m at bad
  cases e : guess (act p y) y 0 <;> simp [e] at bad

def fixed (a : Stream) : Policy := fun n _ => a n

theorem replay (m h : Stream) (i : Nat) :
    (run m (fixed (fun _ => false)) h i ^^ run m (fixed (fun _ => true)) h i) = m i := by
  rw [run,run]
  unfold fixed
  cases h i <;> cases m i <;> rfl

private theorem bit (h a b m k : Bool) :
    (((h ^^ (m && a)) ^^ (k && a)) = ((h ^^ (m && b)) ^^ (k && b))) ↔
    (a ≠ b → m = k) := by
  cases h <;> cases a <;> cases b <;> cases m <;> cases k <;> decide

private theorem under (m k h : Stream) (p : Policy) (i : Nat) :
    recover k p (run m p h) i =
      ((h i ^^ (m i && act p (run m p h) i)) ^^ (k i && act p (run m p h) i)) := by
  change (run m p h i ^^ (k i && act p (run m p h) i)) = _
  rw [run]
  rfl

-- The alternative tape must be the same in both replays.
theorem compatible (m k h : Stream) (p q : Policy) :
    (∃ t : Stream, run k p t = run m p h ∧ run k q t = run m q h) ↔
    (∀ i, act p (run m p h) i ≠ act q (run m q h) i → m i = k i) := by
  have e : recover k p (run m p h) = recover k q (run m q h) ↔
      (∀ i, act p (run m p h) i ≠ act q (run m q h) i → m i = k i) := by
    rw [funext_iff]
    apply forall_congr'
    intro i
    rw [under,under]
    exact bit _ _ _ _ _
  rw [← e]
  constructor
  · rintro ⟨t,hp,hq⟩
    rw [← hp,← hq,undo,undo]
  · intro eq
    refine ⟨recover k p (run m p h),realise _ _ _,?_⟩
    rw [eq,realise]
end DeepThought.ControlReplay
