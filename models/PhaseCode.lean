import Mathlib.Algebra.Group.Hom.Basic

/-! A finite torsion code cannot identify a lift, even with adaptive probes. -/
namespace DeepThought.PhaseCode

variable {X M : Type*} [AddCommGroup X]

def run (f : X → X) (probe : ℕ → M → X → X × M) (x : X) (m : M) :
    ℕ → X × M
  | 0 => (x,m)
  | n+1 =>
    let prev := run f probe x m n
    let request := probe n prev.2 prev.1
    (f prev.1 + request.1, request.2)

def liftMap (A D : X →+ X) (q : ℕ) (x : X) := A x + q • D x

theorem restriction (A D : X →+ X) (q : ℕ) (x : X) (hx : q • x = 0) :
    liftMap A D q x = A x := by
  rw [liftMap, ← map_nsmul, hx, map_zero, add_zero]

theorem adaptive (A D : X →+ X) (q : ℕ) (probe : ℕ → M → X → X × M)
    (closed : ∀ i m x, q • x = 0 → q • (probe i m x).1 = 0)
    (x : X) (m : M) (hx : q • x = 0) (n : ℕ) :
    run (liftMap A D q) probe x m n = run A probe x m n ∧
      q • (run A probe x m n).1 = 0 := by
  induction n with
  | zero => exact ⟨rfl,hx⟩
  | succ n ih =>
    obtain ⟨eq,h⟩ := ih
    constructor
    · simp only [run, eq, restriction A D q _ h]
    · simp only [run, nsmul_add, ← map_nsmul, h, map_zero, zero_add]
      exact closed n _ _ h

theorem separating_probe (A D E : X →+ X) (q : ℕ) (x : X) :
    liftMap A D q x = liftMap A E q x ↔ D (q • x) = E (q • x) := by
  simp only [liftMap, add_right_inj, map_nsmul]

def shift (g : X → X → X → X) (x : X × X × X × X) : X × X × X × X :=
  (x.2.1, x.2.2.1, x.2.2.2, x.1 + g x.2.1 x.2.2.1 x.2.2.2)

def undo (g : X → X → X → X) (y : X × X × X × X) : X × X × X × X :=
  (y.2.2.2 - g y.1 y.2.1 y.2.2.1, y.1, y.2.1, y.2.2.1)

theorem reversible (g : X → X → X → X) :
    Function.LeftInverse (undo g) (shift g) ∧ Function.RightInverse (undo g) (shift g) := by
  constructor
  · intro x
    simp [shift, undo]
  · intro y
    simp [shift, undo]

end DeepThought.PhaseCode
