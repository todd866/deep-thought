import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-! Closed three-way coupling versus one separable probe. No physical
identification or arithmetic circuit lower bound is assumed here. -/
namespace DeepThought.ScalarResponse
open Finset
noncomputable section

variable {n : ℕ}
abbrev Link (n : ℕ) := Fin n → Fin n → ℝ

def product (A B : Link n) (i j : Fin n) := ∑ k, A i k * B k j

def response (A B C : Link n) := ∑ i, ∑ j, product A B i j * C i j

def probe (i j : Fin n) : Link n := fun x y => if x = i ∧ y = j then 1 else 0

theorem single (A B : Link n) (i j : Fin n) :
    response A B (probe i j) = product A B i j := by
  classical
  simp [response,probe, ite_and]

theorem perturb (A B C : Link n) (i j : Fin n) (t : ℝ) :
    response A B (fun x y => C x y + t * probe i j x y) =
      response A B C + t * product A B i j := by
  conv_rhs => rw [← single A B i j]
  simp only [response, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  ring

theorem separable (A B : Link n) (u v : Fin n → ℝ) :
    response A B (fun i j => u i * v j) =
      ∑ k, (∑ i, u i * A i k) * (∑ j, B k j * v j) := by
  simp only [response, product, Finset.sum_mul, Finset.mul_sum]
  calc
    _ = ∑ i, ∑ k, ∑ j, A i k * B k j * (u i * v j) := by
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro k _
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      ring

-- Three layers with symmetric links and no links within a layer.
def edge (A B C : Link n) (x y : Fin 3 × Fin n) : ℝ :=
  match x.1, y.1 with
  | 0,1 => A x.2 y.2
  | 1,0 => A y.2 x.2
  | 1,2 => B x.2 y.2
  | 2,1 => B y.2 x.2
  | 0,2 => C x.2 y.2
  | 2,0 => C y.2 x.2
  | _,_ => 0

def walk (A B C : Link n) (x y z : Fin 3 × Fin n) :=
  edge A B C x y * edge A B C y z * edge A B C z x

theorem both_directions (A B C : Link n) :
    (∑ i, ∑ j, ∑ k, (walk A B C (0,i) (1,k) (2,j) +
      walk A B C (0,i) (2,j) (1,k))) = 2 * response A B C := by
  simp only [response, product, Finset.sum_mul, Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  change A i k * B k j * C i j + C i j * B k j * A i k = _
  ring

end
end DeepThought.ScalarResponse
