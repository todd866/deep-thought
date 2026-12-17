import Std

/-! The metric and induced-map steps of the game filtration argument.
The passage from contiguous simplicial maps to equal homology maps is
a hypothesis of the second step, not a computed chain complex. -/
namespace DeepThought.SquareFold

def Short {X : Type} (d : X → X → Nat) (f : X → X) : Prop :=
  ∀ x y, d (f x) (f y) ≤ d x y

theorem mixed {X : Type} (d : X → X → Nat)
    (triangle : ∀ x y z, d x z ≤ d x y + d y z)
    (f g : X → X) (hf : Short d f) (step : ∀ y, d (f y) (g y) ≤ 1)
    (x y : X) (r : Nat) (close : d x y ≤ r) :
    d (f x) (g y) ≤ r + 1 :=
  Nat.le_trans (triangle (f x) (f y) (g y)) (Nat.add_le_add (Nat.le_trans (hf x y) close) (step y))

theorem scaled (a r : Nat) : 2*a ≤ r ↔ a ≤ r/2 := by omega

/-- The two directions on image elements are inverses. -/
theorem image {A B C D : Type} (i : A → B) (j : C → D)
    (p : A → C) (s : C → A) (q : B → D) (t : D → B)
    (src : ∀ c, p (s c) = c) (dst : ∀ d, q (t d) = d)
    (factor : ∀ a, i a = t (j (p a))) :
    (∀ b, (∃ a, i a = b) → (∃ c, j c = q b) ∧ t (q b) = b) ∧
    (∀ d, (∃ c, j c = d) → (∃ a, i a = t d) ∧ q (t d) = d) := by
  constructor
  · rintro b ⟨a,rfl⟩
    rw [factor, dst]
    exact ⟨⟨p a,rfl⟩,rfl⟩
  · rintro d ⟨c,rfl⟩
    exact ⟨⟨s c, by rw [factor,src]⟩,dst _⟩

end DeepThought.SquareFold
