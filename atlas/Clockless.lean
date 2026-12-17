import Init

namespace DeepThought.Clockless

variable {X F : Type}

def Extends (r : X → F → Prop) (x y : X) : Prop :=
  ∀ f, r x f → r y f

/-- No invariant asymmetric direction can select a pair a symmetry exchanges. -/
theorem swap (arrow : X → X → Prop) (σ : X → X) (x y : X)
    (hx : σ x = y) (hy : σ y = x)
    (invariant : ∀ a b, arrow a b → arrow (σ a) (σ b))
    (asymmetric : ∀ a b, arrow a b → ¬arrow b a) : ¬arrow x y := by
  intro h
  apply asymmetric x y h
  simpa only [hx,hy] using invariant x y h

/-- Mutual extension identifies exactly equal records, even for distinct states. -/
theorem same (r : X → F → Prop) (x y : X) :
    (Extends r x y ∧ Extends r y x) ↔ r x = r y := by
  constructor
  · intro h
    exact funext fun f => propext ⟨h.1 f,h.2 f⟩
  · intro h
    unfold Extends
    rw [h]
    exact ⟨fun _ a => a, fun _ a => a⟩

/-- Every preorder can already be encoded in the choice of facts. -/
theorem encode (p : X → X → Prop) (refl : ∀ x, p x x)
    (trans : ∀ a b c, p a b → p b c → p a c) (x y : X) :
    Extends (fun a f => p f a) x y ↔ p x y :=
  ⟨fun h => h x (refl x), fun h f g => trans f x y g h⟩

/-- Reversing which polarity counts as recorded reverses the inferred order. -/
theorem polarity (r : X → F → Prop) (x y : X) :
    Extends (fun a f => ¬ r a f) x y ↔ Extends r y x := by
  classical
  exact ⟨fun h f g => Classical.byContradiction fun n => h f n g,
    fun h f n g => n (h f g)⟩

end DeepThought.Clockless

namespace DeepThought.Clockless

variable {X : Type}

def Linked (g : X → X → Prop) (x f : X) : Prop := x = f ∨ g x f

/-- Closed-neighbourhood inclusion is preserved by every graph automorphism. -/
theorem structural (g : X → X → Prop) (σ : X → X)
    (onto : ∀ f, ∃ a, σ a = f) (inj : ∀ a b, σ a = σ b → a = b)
    (edge : ∀ a b, g (σ a) (σ b) ↔ g a b) (x y : X) :
    Extends (Linked g) (σ x) (σ y) ↔ Extends (Linked g) x y := by
  have link (a b : X) : Linked g (σ a) (σ b) ↔ Linked g a b :=
    or_congr ⟨inj a b, congrArg σ⟩ (edge a b)
  constructor
  · exact fun h f a => (link y f).mp (h (σ f) ((link x f).mpr a))
  · intro h f
    obtain ⟨a,rfl⟩ := onto f
    exact fun t => (link y a).mpr (h a ((link x a).mp t))

/-- An undirected three-vertex star. Neither leaf is labelled first. -/
theorem fork :
    let g : Option Bool → Option Bool → Prop := fun a b =>
      (a = none ∧ b ≠ none) ∨ (b = none ∧ a ≠ none)
    let p := Extends (Linked g)
    (∀ b, p (some b) none ∧ ¬p none (some b)) ∧
    ¬p (some true) (some false) ∧ ¬p (some false) (some true) := by
  dsimp only [Extends, Linked]
  constructor
  · intro b
    constructor
    · intro f _
      cases f <;> simp
    · intro h
      have a := h (some (!b)) (by simp)
      cases b <;> simp at a
  · constructor
    · intro h
      have a := h (some true) (by simp)
      simp at a
    · intro h
      have a := h (some false) (by simp)
      simp at a

end DeepThought.Clockless
