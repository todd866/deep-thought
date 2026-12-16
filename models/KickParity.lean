import KickScale
import Mathlib.Algebra.BigOperators.Group.Finset.Pi

/-! Push a binary row onto a quotient by summing on each fibre. A
difference along an edge preserves the parity in that whole orbit. -/
namespace DeepThought.KickParity
open Function Equiv.Perm KickFlow KickScale Finset
noncomputable section
open scoped Classical
variable {n : ℕ} {I J K : Type*} [Fintype I]

def push (p : I → J) : (I → Bit) →+ (J → Bit) where
  toFun x := ∑ i, Pi.single (p i) (x i)
  map_zero' := by simp
  map_add' a b := by simp [Pi.single_add,sum_add_distrib]

theorem fibre (p : I → J) (x : I → Bit) (j : J) :
    push p x j = ∑ i, if p i = j then x i else 0 := by
  change (∑ i, Pi.single (p i) (x i) : J → Bit) j = _
  rw [Finset.sum_apply]
  apply sum_congr rfl
  intro i _
  rw [Pi.single_apply]
  by_cases h : p i = j
  · simp [h]
  · simp [h,Ne.symm h]

theorem token (p : I → J) (i : I) (b : Bit) :
    push p (Pi.single i b) = Pi.single (p i) b := by
  change (∑ j, Pi.single (p j) ((Pi.single i b : I → Bit) j) : J → Bit) = _
  rw [sum_eq_single i]
  · simp
  · intro j _ ne
    simp [ne]
  · simp

theorem compose [Fintype J] (p : I → J) (q : J → K) (x : I → Bit) :
    push q (push p x) = push (q ∘ p) x := by
  change push q (∑ i, Pi.single (p i) (x i)) = _
  rw [map_sum]
  change _ = (∑ i, Pi.single (q (p i)) (x i) : K → Bit)
  apply sum_congr rfl
  intro i _
  exact token q (p i) (x i)

theorem identity (x : I → Bit) : push id x = x := by
  funext i
  simp [fibre]

abbrev Orbit (d : Equiv.Perm (Fin n)) := Quotient (SameCycle.setoid d)

def orbit (d : Equiv.Perm (Fin n)) : Fin n → Orbit d := Quotient.mk _

def parity (d : Equiv.Perm (Fin n)) := push (orbit d)

theorem all_parities (d : Equiv.Perm (Fin n)) : Surjective (parity d) := by
  let : Fintype (Orbit d) := Fintype.ofFinite _
  intro y
  have sec : orbit d ∘ Quotient.out = id := funext fun c => Quotient.out_eq c
  refine ⟨push Quotient.out y,?_⟩
  unfold parity
  rw [compose,sec,identity]

theorem shifted (d : Equiv.Perm (Fin n)) (x : Row n) :
    parity d (shift d x) = parity d x := by
  funext c
  rw [parity,fibre,fibre]
  apply Fintype.sum_equiv d.symm
  intro j
  have h : orbit d j = orbit d (d.symm j) := by
    apply Quotient.sound
    exact (sameCycle_symm_apply_right.mpr SameCycle.rfl)
  by_cases eq : orbit d (d.symm j) = c <;> simp [shift,h,eq]

theorem cancels (d : Equiv.Perm (Fin n)) (x : Row n) : parity d (diff d x) = 0 := by
  rw [diff,map_add,shifted,← map_add,twice,map_zero]

end
end DeepThought.KickParity
