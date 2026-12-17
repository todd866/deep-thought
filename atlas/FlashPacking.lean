import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Logic.Function.Iterate

namespace DeepThought.FlashPacking

/-- The flashing states. -/
abbrev F (X : Type*) (flash : X → Prop) := {x // flash x}

/-- Flashing states whose `(k+1)`-st iterate does not flash (the "misses"). -/
abbrev M (X : Type*) (g : X → X) (flash : X → Prop) (k : ℕ) :=
  {x // flash x ∧ ¬ flash (g^[k + 1] x)}

variable {X : Type*} {g : X → X} {flash : X → Prop} {k : ℕ}

/-- If iterates at slots `i ≤ j` agree, the earlier point is the later one
pushed forward by `j - i` steps (the update is injective). -/
theorem eq_iterate_of_iterate_eq (hg : Function.Injective g) {i j : ℕ} (hij : i ≤ j)
    {a b : X} (h : g^[i] a = g^[j] b) : a = g^[j - i] b := by
  cases Nat.exists_eq_add_of_le hij with
  | intro d hd =>
    subst hd
    have h1 : g^[i] a = g^[i] (g^[d] b) := by rw [h, Function.iterate_add_apply]
    rw [Nat.add_sub_cancel_left]
    exact (hg.iterate i) h1

/-- Two occupied slots with `p ≤ q` coincide only when they are the same slot of
the same state: a displacement `0 < q - p ≤ k` would make a flashing state flash again. -/
theorem slot_eq_slot_of_le (hg : Function.Injective g)
    (hquiet : ∀ x, flash x → ∀ i : ℕ, 0 < i → i ≤ k → ¬ flash (g^[i] x))
    {p q : ℕ} (_hp : p < k + 1) (hq : q < k + 1) (hpq : p ≤ q) {u u' : F X flash}
    (h : g^[p] ↑u = g^[q] ↑u') : p = q ∧ u.val = u'.val := by
  have key : ↑u = g^[q - p] ↑u' := eq_iterate_of_iterate_eq hg hpq h
  cases Nat.eq_zero_or_pos (q - p) with
  | inl h0 =>
    have e : p = q := by omega
    rw [e] at h
    exact ⟨e, (hg.iterate q) h⟩
  | inr hpos =>
    have hle : q - p ≤ k := by omega
    have hfl : flash (g^[q - p] ↑u') := by rw [← key]; exact u.2
    exact absurd hfl (hquiet _ u'.2 _ hpos hle)

theorem slot_eq_slot (hg : Function.Injective g)
    (hquiet : ∀ x, flash x → ∀ i : ℕ, 0 < i → i ≤ k → ¬ flash (g^[i] x))
    {i j : ℕ} (hi : i < k + 1) (hj : j < k + 1) {x x' : F X flash}
    (h : g^[i] ↑x = g^[j] ↑x') : i = j ∧ x.val = x'.val := by
  cases le_total i j with
  | inl hij => exact slot_eq_slot_of_le hg hquiet hi hj hij h
  | inr hji =>
    have r := slot_eq_slot_of_le hg hquiet hj hi hji h.symm
    exact ⟨r.1.symm, r.2.symm⟩

/-- An occupied slot never equals the exit point of a miss. -/
theorem slot_ne_miss (hg : Function.Injective g)
    (hquiet : ∀ x, flash x → ∀ i : ℕ, 0 < i → i ≤ k → ¬ flash (g^[i] x))
    {i : ℕ} (hi : i < k + 1) {x : F X flash} {y : M X g flash k}
    (h : g^[i] ↑x = g^[k + 1] ↑y) : False := by
  have key : ↑x = g^[k + 1 - i] ↑y := eq_iterate_of_iterate_eq hg (Nat.le_of_lt hi) h
  have hfx : flash (g^[k + 1 - i] ↑y) := by rw [← key]; exact x.2
  by_cases h0 : i = 0
  · rw [h0, Nat.sub_zero] at hfx
    exact y.2.2 hfx
  · exact hquiet _ y.2.1 _ (by omega) (by omega) hfx

/-- Slot `(i, x)` goes to `g^[i] x`; a miss `y` goes to its exit point `g^[k+1] y`. -/
def pack (X : Type*) (g : X → X) (flash : X → Prop) (k : ℕ) :
    (Fin (k + 1) × F X flash) ⊕ M X g flash k → X
  | .inl (i, x) => g^[i.val] x
  | .inr y => g^[k + 1] y

theorem pack_injective (hg : Function.Injective g)
    (hquiet : ∀ x, flash x → ∀ i : ℕ, 0 < i → i ≤ k → ¬ flash (g^[i] x)) :
    Function.Injective (pack X g flash k) := by
  intro a b h
  cases a with
  | inl p =>
    cases b with
    | inl q =>
      cases p with
      | mk i x =>
        cases q with
        | mk j x' =>
          simp only [pack] at h
          have e := slot_eq_slot hg hquiet i.isLt j.isLt h
          rw [Fin.ext e.1, Subtype.ext e.2]
    | inr y' =>
      simp only [pack] at h
      exact (slot_ne_miss hg hquiet p.1.isLt h).elim
  | inr y =>
    cases b with
    | inl q =>
      simp only [pack] at h
      exact (slot_ne_miss hg hquiet q.1.isLt h.symm).elim
    | inr y' =>
      simp only [pack] at h
      rw [Subtype.ext ((hg.iterate (k + 1)) h)]

/-- Finite packing bound: `k + 1` quiet slots per flashing state, plus one exit
point per miss, are all distinct points of `X`. -/
theorem packing_bound [Finite X] (hg : Function.Injective g)
    (hquiet : ∀ x, flash x → ∀ i : ℕ, 0 < i → i ≤ k → ¬ flash (g^[i] x)) :
    (k + 1) * Nat.card (F X flash) + Nat.card (M X g flash k) ≤ Nat.card X := by
  have h1 := Nat.card_le_card_of_injective _ (pack_injective hg hquiet)
  rwa [Nat.card_sum, Nat.card_prod, Nat.card_fin] at h1

theorem one_le_card_of_nonempty {α : Type*} [Finite α] (h : Nonempty α) : 1 ≤ Nat.card α := by
  cases h with
  | intro a =>
    have hinj : Function.Injective (fun _ : Fin 1 => a) := fun i j _ => Subsingleton.elim i j
    simpa only [Nat.card_fin] using Nat.card_le_card_of_injective _ hinj

theorem two_le_card {α : Type*} [Finite α] {x y : α} (hxy : x ≠ y) : 2 ≤ Nat.card α := by
  have hinj : Function.Injective (fun i : Fin 2 => if i.val = 0 then x else y) := by
    intro i j h
    by_cases hi0 : i.val = 0
    · by_cases hj0 : j.val = 0
      · simp only [ite_eq_left hi0, ite_eq_left hj0] at h
        exact Fin.ext (hi0.trans hj0.symm)
      · simp only [ite_eq_left hi0, ite_eq_right hj0] at h
        exact absurd h hxy
    · by_cases hj0 : j.val = 0
      · simp only [ite_eq_right hi0, ite_eq_left hj0] at h
        exact absurd h.symm hxy
      · simp only [ite_eq_right hi0, ite_eq_right hj0] at h
        have h1 := i.isLt
        have h2 := j.isLt
        exact Fin.ext (by omega)
  simpa only [Nat.card_fin] using Nat.card_le_card_of_injective _ hinj

/-- Specialized bound: two observed flashing starts with opposite return outcomes
(one stays quiet at `k + 1`, one flashes again at `k + 1`) give at least `2 * k + 3` states. -/
theorem two_starts_bound [Finite X] (hg : Function.Injective g)
    (hquiet : ∀ x, flash x → ∀ i : ℕ, 0 < i → i ≤ k → ¬ flash (g^[i] x))
    {y z : X} (hy : flash y) (hy' : ¬ flash (g^[k + 1] y))
    (hz : flash z) (hz' : flash (g^[k + 1] z)) : 2 * k + 3 ≤ Nat.card X := by
  have hyz : y ≠ z := fun e => hy' (by rw [e]; exact hz')
  have hF : 2 ≤ Nat.card (F X flash) :=
    two_le_card (x := ⟨y, hy⟩) (y := ⟨z, hz⟩) (fun e => hyz (congrArg Subtype.val e))
  have hM : 1 ≤ Nat.card (M X g flash k) := one_le_card_of_nonempty ⟨⟨y, hy, hy'⟩⟩
  have hmul : 2 * (k + 1) ≤ Nat.card (F X flash) * (k + 1) :=
    Nat.mul_le_mul_right (k + 1) hF
  calc
    2 * k + 3 = 2 * (k + 1) + 1 := by omega
    _ ≤ Nat.card (F X flash) * (k + 1) + Nat.card (M X g flash k) :=
      Nat.add_le_add hmul hM
    _ = (k + 1) * Nat.card (F X flash) + Nat.card (M X g flash k) := by rw [Nat.mul_comm]
    _ ≤ Nat.card X := packing_bound hg hquiet

end DeepThought.FlashPacking
