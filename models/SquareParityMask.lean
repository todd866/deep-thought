import SquareParityCoupling
import SquareParityXor

namespace DeepThought.SquareParityMask
open DeepThought.SquareParityCoupling DeepThought.SquareParityXor Finset

theorem best (l : Bool) (f : Bool → Bool) :
    wins l f ≤ wins l (fun y => l && y) := by
  have h := scores.2.2.2
  simp only [List.all_eq_true, decide_eq_true_eq] at h
  have mem (a : Bool) : a ∈ [true,false] := by cases a <;> simp
  have he : (fun y : Bool => if y then f true else f false) = f := by
    funext y
    cases y <;> rfl
  simpa only [he] using h l (mem l) (f false) (mem _) (f true) (mem _)

/-- A uniform input tail passes through a permutation that may vary
with the hidden state. Averaging over the tail removes this dependence. -/
theorem mask {W : Type} [Fintype W] (σ : Bool → Bool → Bool → Equiv.Perm W)
    (l : Bool) (f : W → Bool → Bool) :
    (∑ w, mass l (fun a r x => f (σ a r x w) (xor a x) == xor a r)) =
      ∑ w, wins l (f w) := by
  have cell (a r x : Bool) :
      (∑ w, if (f (σ a r x w) (xor a x) == xor a r) then weight l a r x else 0) =
      ∑ w, if (f w (xor a x) == xor a r) then weight l a r x else 0 :=
    Equiv.sum_comp (σ a r x) (fun w => if (f w (xor a x) == xor a r) then weight l a r x else 0)
  simp only [wins, mass, both, sum_add_distrib, cell]

abbrev Tail := Finset (Fin 63)

theorem tail_bound (err : Bool → Bool → Bool → Tail) (l : Bool)
    (f : Tail → Bool → Bool) :
    (∑ w, mass l (fun a r x => f (toggle (err a r x) w) (xor a x) == xor a r)) ≤
      Fintype.card Tail * wins l (fun y => l && y) := by
  rw [mask (fun a r x => toggle (err a r x))]
  simpa using sum_le_sum (s := univ) (fun w _ => best l (f w))

theorem tail_attains (err : Bool → Bool → Bool → Tail) (l : Bool) :
    (∑ w : Tail, mass l (fun a r x =>
      (fun (_ : Tail) y => l && y) (toggle (err a r x) w) (xor a x) == xor a r)) =
      Fintype.card Tail * wins l (fun y => l && y) := by
  simp [wins]

end DeepThought.SquareParityMask
