import Mathlib

namespace DeepThought.DialDirection

-- Two half-turn sensors separated by m ticks on a 2n tick dial.
def read (n m x : ℤ) : Bool × Bool :=
  (decide (x < n), decide (m ≤ x ∧ x < n+m))

def step (n d x : ℤ) := if x+d < 2*n then x+d else x+d-2*n

def forward (u v : Bool × Bool) : Prop := v = (!u.2, u.1)

variable {n m d x : ℤ}

theorem decode (hm : 2*m ≤ n) (hd : 0 < d) (hs : d ≤ m)
    (hx : 0 ≤ x) (hu : x < 2*n)
    (hc : read n m x ≠ read n m (step n d x)) :
    forward (read n m x) (read n m (step n d x)) := by
  have cases4 (z : ℤ) :
      (z < m ∧ read n m z = (true,false)) ∨
      (m ≤ z ∧ z < n ∧ read n m z = (true,true)) ∨
      (n ≤ z ∧ z < n+m ∧ read n m z = (false,true)) ∨
      (n+m ≤ z ∧ read n m z = (false,false)) := by
    simp [read]
    omega
  rcases cases4 x with ⟨_,h⟩|⟨_,_,h⟩|⟨_,_,h⟩|⟨_,h⟩ <;>
    rcases cases4 (step n d x) with ⟨_,g⟩|⟨_,_,g⟩|⟨_,_,g⟩|⟨_,g⟩ <;>
    rw [h,g] at hc ⊢ <;> first | exact (hc rfl).elim | rfl | unfold step at * <;> split_ifs at * <;> omega

theorem asymmetric (u v : Bool × Bool) (h : forward u v) : ¬ forward v u := by
  obtain ⟨a,b⟩ := u
  cases a <;> cases b <;> unfold forward at * <;> subst v <;> decide

-- Both directions can give the very same changed pair, even at known speed.
theorem ambiguous (hm : 0 < m) (hs : m < d) (hd : d ≤ n) :
    let a := n+m-d
    let b := 2*n+m-d
    0 ≤ a ∧ a < 2*n ∧ 0 ≤ b ∧ b < 2*n ∧
    read n m a = (true,true) ∧ read n m (step n d a) = (false,false) ∧
    read n m (step n d b) = (true,true) ∧ read n m b = (false,false) := by
  simp [read,step]
  split_ifs <;> simp <;> omega

-- Reflections matching each sensor separately reverse every step.
def mirror (n x : ℤ) := if x < n then n-1-x else 3*n-1-x

theorem reflected (hd : 0 < d) (hs : d ≤ n) (hx : 0 ≤ x) (hu : x < 2*n) :
    0 ≤ mirror n x ∧ mirror n x < 2*n ∧
    (read n m (mirror n x)).1 = (read n m x).1 ∧
    step n d (mirror n (step n d x)) = mirror n x := by
  simp [mirror,read,step]
  split_ifs <;> simp <;> omega

-- At a change event the previous first sensor is sufficient.
abbrev Reading := Bool × Bool

theorem oneBit (u v : Reading) (h : forward u v ∨ forward v u) :
    forward u v ↔ u.1 = v.2 := by
  rcases h with h|h
  · unfold forward at h
    subst v
    exact iff_of_true rfl rfl
  · unfold forward at h
    subst u
    obtain ⟨a,b⟩ := v
    unfold forward; cases a <;> cases b <;> decide

def answer (u v : Reading) : ℤ :=
  if u = v then 0 else if u.1 = v.2 then 1 else -1

-- If repeats must be distinguished too, all four previous labels are necessary.
theorem fullMemory {M : Type} (save : Reading → M) (report : M → Reading → ℤ)
    (ok : ∀ u v, (u = v ∨ forward u v ∨ forward v u) →
      report (save u) v = answer u v) : Function.Injective save := by
  have sep : ∀ u w : Reading, u ≠ w → ∃ v : Reading,
      (u = v ∨ forward u v ∨ forward v u) ∧
      (w = v ∨ forward w v ∨ forward v w) ∧ answer u v ≠ answer w v := by
    unfold forward
    decide
  intro u w he
  by_contra hn
  obtain ⟨v,hu,hw,ne⟩ := sep u w hn
  apply ne
  rw [← ok u v hu, ← ok w v hw, he]

end DeepThought.DialDirection
