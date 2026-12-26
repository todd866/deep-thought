import Mathlib
namespace DeepThought.RecordLoopMemory
variable {G : Type} [Group G]

-- Each bank cube carries its own vertex potentials.
def edge (x y : G) := x⁻¹*y

theorem cancel (x y z : G) : edge x y * edge y z = edge x z := by
  simp [edge,← mul_assoc]

theorem flat (x y z w : G) : edge x y * edge y w = edge x z * edge z w := by
  rw [cancel,cancel]

theorem reverse (x y : G) : edge y x = (edge x y)⁻¹ := by simp [edge]

-- A prescribed injection on a subset of a finite register extends to a permutation.
theorem extend {R : Type} [Fintype R] (S : Set R) (f : S → R) (hf : Function.Injective f) :
    ∃ p : Equiv.Perm R, ∀ x : S, p x = f x := by
  classical
  let e := Equiv.ofInjective f hf
  refine ⟨e.extendSubtype,fun x => ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem e _ x.property]
  rfl

theorem historyCount (k : ℕ) :
    Fintype.card (Fin 3 → Equiv.Perm (Fin k)) = (Nat.factorial k)^3 := by
  simp [Fintype.card_fun,Fintype.card_perm]

theorem lower {R : Type} [Fintype R] (k : ℕ)
    (f : (Fin 3 → Equiv.Perm (Fin k)) → R) (hf : Function.Injective f) :
    (Nat.factorial k)^3 ≤ Fintype.card R := by
  rw [← historyCount]
  exact Fintype.card_le_of_injective f hf

theorem cycles (q : ℕ) (hq : 1 ≤ q) :
    6*q^3 + 1 = 6*q^2 + (1 + 6*q^2*(q-1)) := by
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hq
  rw [ht, Nat.add_sub_cancel_left]
  ring
end DeepThought.RecordLoopMemory
