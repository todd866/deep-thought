import SquareLocal
import Mathlib.Tactic.Abel

/-! Polynomial reference cancellation, over any additive commutative group.
The sampling law on the torus is treated separately. -/
namespace DeepThought.PhaseDrift
open Function
variable {G : Type*} [AddCommGroup G]

def diff (x : ℕ → G) (i : ℕ) := x (i+1) - x i

def residual (k : ℕ) (x : ℕ → G) (i : ℕ) :=
  x (i+k) - ∑ j ∈ Finset.range k, x (i+j)

def triple (k : ℕ) (x : ℕ → G) (i : ℕ) :=
  x i - x (i+k) - x (i+k) + x (i+k+1)

theorem commute (k : ℕ) (x : ℕ → G) :
    diff (residual k x) = residual k (diff x) := by
  funext i
  simp only [residual,diff,Finset.sum_sub_distrib, Nat.add_right_comm i 1]
  abel

theorem slide (k : ℕ) (x : ℕ → G) : diff (residual k x) = triple k x := by
  rw [commute]
  funext i
  have telescope : ∀ n : ℕ, (∑ j ∈ Finset.range n, diff x (i+j)) = x (i+n)-x i := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,ih,diff, Nat.add_succ]
      abel
  unfold residual triple
  rw [telescope,diff]
  abel

theorem repeated (k n : ℕ) (x : ℕ → G) :
    diff^[n] (residual k x) = residual k (diff^[n] x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply',ih,commute,iterate_succ_apply']

theorem cancel (k r : ℕ) (x u : ℕ → G) (d : G)
    (law : residual k x = fun _ => d) (drift : diff^[r+1] u = 0) :
    diff^[r] (triple k (x+u)) = 0 := by
  have eq : residual k (x+u) = (fun _ => d) + residual k u := by
    rw [← law]
    funext i
    simp only [residual,Pi.add_apply,Finset.sum_add_distrib]
    abel
  have e : diff (residual k (x+u)) = diff (residual k u) := by
    rw [eq]
    funext i
    simp [diff]
  rw [← slide,e,← iterate_succ_apply,repeated,drift]
  funext i
  simp [residual]

theorem affine (a b : G) :
    diff^[2] (fun i => a + i • b) = 0 := by
  funext i
  simp [Function.iterate_succ_apply,diff,add_smul]

theorem five (k : ℕ) (x : ℕ → G) (i : ℕ) :
    diff (triple k x) i =
      -x i + x (i+1) + 2 • x (i+k) - 3 • x (i+k+1) + x (i+k+2) := by
  simp only [diff,triple,Nat.add_right_comm i 1]
  abel

end DeepThought.PhaseDrift
