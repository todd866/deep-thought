import Std

namespace DeepThought.DelayLaw

variable {X : Type}

def stream (g : X → X) (obs : X → Bool) (x : X) : Nat → Bool
  | 0 => obs x
  | n + 1 => stream g obs (g x) n

def Same (g : X → X) (obs : X → Bool) (k : Nat) (x y : X) : Prop :=
  ∀ i < k, stream g obs x i = stream g obs y i

theorem same_succ (g : X → X) (obs : X → Bool) (k : Nat) {x y : X}
    (hs : Same g obs k x y) (h : stream g obs x k = stream g obs y k) :
    Same g obs (k + 1) x y := by
  intro i hi
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | he
  · exact hs i hlt
  · subst he
    exact h

theorem forever_of_record (g : X → X) (obs : X → Bool) (k : Nat)
    (h : ∀ x y, Same g obs k x y → stream g obs x k = stream g obs y k) :
    ∀ x y, Same g obs k x y → ∀ n, stream g obs x n = stream g obs y n := by
  intro x y hs n
  induction n generalizing x y with
  | zero =>
    cases k with
    | zero => exact h x y hs
    | succ k => exact hs 0 (Nat.zero_lt_succ k)
  | succ n ih =>
    have ext := same_succ g obs k hs (h x y hs)
    exact ih (g x) (g y) (fun i hi => ext (i+1) (Nat.succ_lt_succ hi))

theorem xor_cancel (a b c : Bool) : a = Bool.xor a (Bool.xor b c) → b = c := by
  cases a <;> cases b <;> cases c <;> decide

theorem stream_add (g : X → X) (obs : X → Bool) (add : X → X → X)
    (hg : ∀ x y, g (add x y) = add (g x) (g y))
    (hobs : ∀ x y, obs (add x y) = Bool.xor (obs x) (obs y)) (x y : X) :
    ∀ n, stream g obs (add x y) n = Bool.xor (stream g obs x n) (stream g obs y n) := by
  intro n
  induction n generalizing x y with
  | zero => exact hobs x y
  | succ n ih =>
      simp only [stream]
      rw [hg, ih]

theorem forever_of_attained (g : X → X) (obs : X → Bool) (add : X → X → X)
    (hg : ∀ x y, g (add x y) = add (g x) (g y))
    (hobs : ∀ x y, obs (add x y) = Bool.xor (obs x) (obs y)) (k : Nat) (x : X)
    (hx : ∀ y, Same g obs k x y → stream g obs y k = stream g obs x k) :
    ∀ y z, Same g obs k y z → ∀ n, stream g obs y n = stream g obs z n := by
  refine forever_of_record g obs k ?_
  intro y z hs
  have s : Same g obs k x (add x (add y z)) := by
    intro i hi
    simp only [stream_add g obs add hg hobs, hs i hi, Bool.xor_self, Bool.xor_false]
  have h1 := hx _ s
  simp only [stream_add g obs add hg hobs] at h1
  exact xor_cancel _ _ _ h1.symm

end DeepThought.DelayLaw

namespace DeepThought.DelayLaw

def move (x : Int) := x + 1
def flash (k : Nat) (x : Int) : Bool := decide (x = 0 ∨ x = (k : Int) + 1)

theorem reversible (x : Int) : move (x - 1) = x ∧ move x - 1 = x := by
  unfold move
  omega

theorem at_offset (k i : Nat) (x : Int) :
    stream move (flash k) x i = flash k (x + i) := by
  induction i generalizing x with
  | zero => simp [stream]
  | succ i ih =>
    rw [stream, ih]
    congr 1
    unfold move
    omega

/-- One initial flash fixes k subsequent zeros, then either outcome is possible. -/
theorem delay (k : Nat) :
    (∀ x, flash k x = true → ∀ i : Nat, 0 < i → i ≤ k →
      stream move (flash k) x i = false) ∧
    (∀ b : Bool, ∃ x, flash k x = true ∧ stream move (flash k) x (k+1) = b) := by
  constructor
  · intro x hx i hi hk
    rw [at_offset]
    simp only [flash, decide_eq_true_eq, decide_eq_false_iff_not] at hx ⊢
    omega
  · intro b
    cases b with
    | false =>
      refine ⟨(k : Int)+1, ?_, ?_⟩
      · simp [flash]
      · rw [at_offset]
        simp only [flash, decide_eq_false_iff_not]
        omega
    | true =>
      refine ⟨0, by simp [flash], ?_⟩
      rw [at_offset]
      simp [flash]

end DeepThought.DelayLaw
