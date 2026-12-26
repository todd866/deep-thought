import Mathlib
namespace DeepThought.LockDuration

variable {X : Type*} {F : X → X} {ok : X → Prop} {T : ℕ}

def holds (F : X → X) (ok : X → Prop) (T : ℕ) (x : X) :=
  ∀ i, 0 < i → i ≤ T → ok (F^[i] x)

theorem exclude (rev : Function.Injective F) {x y : X} (bad : ¬ ok x)
    (hy : holds F ok T y) {i j : ℕ} (lt : i < j) (le : j ≤ T)
    (eq : F^[i] x = F^[j] y) : False := by
  have e : x = F^[j-i] y := by
    apply rev.iterate i
    rw [← Function.iterate_add_apply, Nat.add_sub_of_le lt.le]
    exact eq
  exact bad (e.symm ▸ hy (j-i) (by omega) (by omega))

theorem packing {B G : Type*} [Fintype B] [Fintype G] [Fintype X]
    [DecidablePred ok] (rev : Function.Injective F) (pos : 0 < T)
    (b : B → X) (g : G → X) (ib : Function.Injective b) (ig : Function.Injective g)
    (bad : ∀ z, ¬ ok (b z)) (good : ∀ z, ok (g z))
    (hb : ∀ z, holds F ok T (b z)) (hg : ∀ z, holds F ok T (g z)) :
    Fintype.card B * T + Fintype.card G ≤ Fintype.card {x // ok x} := by
  let f : B × Fin T → {x // ok x} := fun ⟨z,i⟩ =>
    ⟨F^[i.val+1] (b z), hb z _ (by omega) (by omega)⟩
  let h : G → {x // ok x} := fun z => ⟨F^[T] (g z), hg z _ pos le_rfl⟩
  have fi : Function.Injective f := by
    rintro ⟨z,i⟩ ⟨w,j⟩ e
    have a : F^[i.val+1] (b z) = F^[j.val+1] (b w) := congrArg Subtype.val e
    rcases lt_trichotomy i.val j.val with l|l|l
    · exact (exclude rev (bad z) (hb w) (by omega) (by omega) a).elim
    · have ij := Fin.ext l
      subst j
      rw [ib (rev.iterate _ a)]
    · exact (exclude rev (bad w) (hb z) (by omega) (by omega) a.symm).elim
  have hi : Function.Injective h := by
    intro z w e
    exact ig (rev.iterate T (congrArg Subtype.val e))
  have dis : ∀ u v, f u ≠ h v := by
    rintro ⟨z,i⟩ v e
    have a : F^[i.val+1] (b z) = F^[T] (g v) := congrArg Subtype.val e
    by_cases l : i.val+1 < T
    · exact exclude rev (bad z) (hg v) l le_rfl a
    rw [show i.val+1 = T by omega] at a
    exact bad z ((rev.iterate T a).symm ▸ good v)
  have inj : Function.Injective (Sum.elim f h) := by
    rintro (a|a) (c|c) e
    · exact congrArg Sum.inl (fi e)
    · exact (dis a c e).elim
    · exact (dis c a e.symm).elim
    · exact congrArg Sum.inr (hi e)
  simpa using Fintype.card_le_of_injective _ inj
end DeepThought.LockDuration
