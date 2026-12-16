import ArrayTrace

/-! One fixed observation channel and the corresponding overwrite channel
on a single cycle. Exactly one symbol is available at each tick. -/
namespace DeepThought.ArrayWindow
open Function ArrayTrace
variable {α : Type*} {n b t : ℕ}
  {d : Equiv.Perm (Fin n)} {g : Equiv.Perm (Board α n b)} {i : Fin n}

def scan (g : Equiv.Perm (Board α n b)) (i : Fin n) (t : ℕ) (y : Board α n b) :
    Fin t → α := fun j => listen g i y j.val

def extend (x : Board α n b) (i : Fin n) (w : Fin t → α) (r : ℕ) : α :=
  if h : r < t then w ⟨r,h⟩ else x i (Fin.last b)

def record (g : Equiv.Perm (Board α n b)) (i : Fin n) (t : ℕ)
    (x : Board α n b) (w : Fin t → α) := drive g i x (extend x i w) t

theorem replay (L : Law d g) (cycle : Covers d i) (enough : (b+1)*n ≤ t)
    (x y : Board α n b) : record g i t x (scan g i t y) = g^[t] y := by
  refine Eq.trans (prefix_eq (h' := listen g i y) ?_) (copy L cycle x y t enough)
  intro r hr
  simp [extend,hr,scan]

theorem observed (L : Law d g) (cycle : Covers d i) (enough : (b+1)*n ≤ t) :
    Injective (scan g i t) := by
  intro x y e
  apply g.injective.iterate t
  rw [← replay L cycle enough x x,e,replay L cycle enough]

theorem steer (L : Law d g) (cycle : Covers d i) (enough : (b+1)*n ≤ t)
    (x : Board α n b) : Surjective (record g i t x) := by
  intro y
  obtain ⟨z,rfl⟩ := g.surjective.iterate t y
  exact ⟨scan g i t z,replay L cycle enough x z⟩

variable [Fintype α]

theorem size (α : Type*) [Fintype α] (n b : ℕ) :
    Fintype.card (Board α n b) = Fintype.card α ^ ((b+1)*n) := by
  simp only [Board,Fintype.card_fun,Fintype.card_fin,Nat.pow_mul]

/-- The console reads and writes in exactly the same time. -/
theorem exchange (L : Law d g) (cycle : Covers d i) :
    Bijective (scan g i ((b+1)*n)) ∧
      ∀ x, Bijective (record g i ((b+1)*n) x) := by
  have eq : Fintype.card (Board α n b) = Fintype.card (Fin ((b+1)*n) → α) := by
    rw [size,Fintype.card_fun,Fintype.card_fin]
  exact ⟨(Fintype.bijective_iff_injective_and_card _).mpr ⟨observed L cycle le_rfl,eq⟩,
    fun x => (Fintype.bijective_iff_surjective_and_card _).mpr ⟨steer L cycle le_rfl x,eq.symm⟩⟩

theorem forget_start (L : Law d g) (cycle : Covers d i)
    (x y : Board α n b) (w : Fin ((b+1)*n) → α) :
    record g i _ x w = record g i _ y w := by
  obtain ⟨z,rfl⟩ := (exchange L cycle).1.2 w
  rw [replay L cycle le_rfl, replay L cycle le_rfl]

variable [Nontrivial α]

/-- Even arbitrary encoders and writers with this many symbols fall short. -/
theorem short (h : t < (b+1)*n) :
    (∀ f : Board α n b → Fin t → α, ¬ Injective f) ∧
    (∀ f : (Fin t → α) → Board α n b, ¬ Surjective f) := by
  have lt : Fintype.card (Fin t → α) < Fintype.card (Board α n b) := by
    rw [size,Fintype.card_fun,Fintype.card_fin]
    exact Nat.pow_lt_pow_right Fintype.one_lt_card h
  exact ⟨fun f inj => lt.not_ge (Fintype.card_le_of_injective f inj),
    fun f onto => lt.not_ge (Fintype.card_le_of_surjective f onto)⟩

theorem sharp (L : Law d g) (cycle : Covers d i) (t : ℕ) (x : Board α n b) :
    (Injective (scan g i t) ↔ (b+1)*n ≤ t) ∧
    (Surjective (record g i t x) ↔ (b+1)*n ≤ t) :=
  ⟨⟨fun inj => le_of_not_gt (fun h => (short h).1 _ inj),observed L cycle⟩,
   ⟨fun onto => le_of_not_gt (fun h => (short h).2 _ onto),fun h => steer L cycle h x⟩⟩

end DeepThought.ArrayWindow
