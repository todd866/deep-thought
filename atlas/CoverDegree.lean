import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace DeepThought.CoverDegree
open Finset

variable {E T S : Type} [Fintype E] [Fintype T] [Fintype S]

/-- A row may enumerate the sheets over each of its edges in a different order. -/
def Upstairs (A : T → E → ℤ) (b : T → ℤ) (σ : T → E → Equiv.Perm S)
    (x : E → S → ℤ) : Prop :=
  ∀ t s, ∑ e, A t e * x e (σ t e s) = b t

omit [Fintype T] in
theorem transfer {A : T → E → ℤ} {b : T → ℤ} {σ : T → E → Equiv.Perm S}
    {x : E → S → ℤ} (fit : Upstairs A b σ x) (t : T) :
    ∑ e, A t e * (∑ s, x e s) = (Fintype.card S : ℤ) * b t := by
  calc
    _ = ∑ e, ∑ s, A t e * x e (σ t e s) := by
      apply sum_congr rfl
      intro e _
      rw [← Finset.mul_sum, Equiv.sum_comp (σ t e) (x e)]
    _ = _ := by rw [Finset.sum_comm]; simp [fit _]

/-- A weighted collection of rows whose boundary is a multiple of m. -/
theorem degreeDvd {A : T → E → ℤ} {b : T → ℤ} {σ : T → E → Equiv.Perm S}
    {x : E → S → ℤ} (fit : Upstairs A b σ x) (z : T → ℤ)
    (g D r : ℕ) (hg : 0 < g) (cop : D.Coprime r)
    (bd : ∀ e, (↑(g*D) : ℤ) ∣ ∑ t, z t * A t e)
    (charge : ∑ t, z t * b t = (↑(g*r) : ℤ)) :
    D ∣ Fintype.card S := by
  have eq : (Fintype.card S : ℤ) * ↑(g*r) =
      ∑ e, (∑ t, z t * A t e) * (∑ s, x e s) := by
    rw [← charge,Finset.mul_sum]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro t _
    rw [mul_left_comm,← transfer fit t,Finset.mul_sum]
    apply sum_congr rfl
    intro e _
    ring
  have dvd : (↑(g*D) : ℤ) ∣ (Fintype.card S : ℤ) * ↑(g*r) := by
    rw [eq]
    exact Finset.dvd_sum fun e _ => dvd_mul_of_dvd_left (bd e) _
  have hd : g*D ∣ Fintype.card S * (g*r) := by exact_mod_cast dvd
  rw [mul_left_comm] at hd
  exact cop.dvd_mul_right.mp (Nat.dvd_of_mul_dvd_mul_left hg hd)

/-- In a cyclic lift, sheet labels i,j,k change the primitive by vertex differences. -/
def value (D r w u i j : ℤ) := u + r*((w+i-j)/D)

theorem liftedTriangle (D g r : ℤ) (pos : D ≠ 0)
    (a b c u v w i j k q : ℤ)
    (ab : D ∣ a+i-j) (bc : D ∣ b+j-k) (ac : D ∣ c+i-k)
    (closed : a+b-c = g*D*q) :
    value D r a u i j + value D r b v j k - value D r c w i k =
      u+v-w + g*r*q := by
  have h : (a+i-j)/D + (b+j-k)/D - (c+i-k)/D = g*q := by
    apply mul_left_cancel₀ pos
    rw [mul_sub,mul_add,Int.mul_ediv_cancel' ab,Int.mul_ediv_cancel' bc,
      Int.mul_ediv_cancel' ac]
    linear_combination closed
  unfold value
  linear_combination r * h

end DeepThought.CoverDegree

namespace DeepThought.CoverDegree

/-- A single scalar solves every face equation for winding 2^(k+1) and charge 2,
    in every field including characteristic two. -/
theorem fieldFamily (K : Type) [Field K] (k : ℕ) :
    ∃ r : K, ∀ a b c u v w q : K, a+b-c = 2^(k+1)*q →
      (u+r*a)+(v+r*b)-(w+r*c) = u+v-w+2*q := by
  have ex : ∃ r : K, r*2^(k+1)=2 := by
    by_cases h : (2:K)=0
    · exact ⟨0,by rw [zero_mul,h]⟩
    · exact ⟨2/2^(k+1), div_mul_cancel₀ _ (pow_ne_zero _ h)⟩
  obtain ⟨r,hr⟩ := ex
  refine ⟨r,?_⟩
  intro a b c u v w q h
  linear_combination r*h + q*hr

end DeepThought.CoverDegree
