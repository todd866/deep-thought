import Mathlib.Algebra.Order.BigOperators.Group.Finset
import ScalarResponse
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

namespace DeepThought.PulseReturn
open Finset ScalarResponse
noncomputable section
variable {ι : Type*} [Fintype ι]

def act (W : ι → ι → ℝ) (x : ι → ℝ) (i : ι) := ∑ j, W i j * x j

def advance (W : ι → ι → ℝ) (p x : ι → ℝ) := fun i => act W x i - p i

theorem reverse (W : ι → ι → ℝ) (p x : ι → ℝ) :
    advance W (advance W p x) x = p := by
  funext i
  simp [advance]

def energy (W : ι → ι → ℝ) (p x : ι → ℝ) :=
  ∑ i, (p i ^ 2 + x i ^ 2 - p i * act W x i)

theorem conserved (W : ι → ι → ℝ) (sym : ∀ i j, W i j = W j i) (p x : ι → ℝ) :
    energy W x (advance W p x) = energy W p x := by
  have swap (y : ι → ℝ) : ∑ i, x i * act W y i = ∑ i, y i * act W x i := by
    simp only [act,Finset.mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [sym i j]
    ring
  unfold energy
  rw [Finset.sum_sub_distrib,swap,← Finset.sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  unfold advance
  ring

def delta [DecidableEq ι] (i j : ι) : ℝ := if j = i then 1 else 0

def third [DecidableEq ι] (W : ι → ι → ℝ) (i : ι) :=
  let x := delta i
  let y := advance W 0 x
  advance W y (advance W x y) i

theorem return_walks [DecidableEq ι] (W : ι → ι → ℝ) (i : ι) (zero : W i i = 0) :
    third W i = ∑ j, ∑ k, W i j * W j k * W k i := by
  have first : advance W 0 (delta i) = fun j => W j i := by
    funext j
    simp [advance,act,delta]
  simp only [third,first]
  simp only [advance,act,mul_sub,Finset.sum_sub_distrib,Finset.mul_sum,delta]
  simp [zero,mul_assoc]

variable {n : ℕ}
theorem symmetric (A B C : Link n) (x y : Fin 3 × Fin n) :
    edge A B C x y = edge A B C y x := by
  rcases x with ⟨i,x⟩
  rcases y with ⟨j,y⟩
  fin_cases i <;> fin_cases j <;> rfl

theorem measured (A B C : Link n) :
    (∑ i, third (edge A B C) (0,i)) = 2 * response A B C := by
  rw [← both_directions]
  apply sum_congr rfl
  intro i _
  rw [return_walks _ _ (by rfl)]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_succ, Finset.sum_add_distrib]
  simp [edge,walk]
  rw [sum_comm, add_comm]
  congr 1
  rw [sum_comm]

end
end DeepThought.PulseReturn

namespace DeepThought.PulseReturn
open Finset
noncomputable section
variable {ι : Type*} [Fintype ι]

theorem pair_bound (w a b : ℝ) : 2*a*(w*b) ≤ |w| * a^2 + |w| * b^2 := by
  rcases le_total 0 w with h|h
  · rw [abs_of_nonneg h]
    nlinarith [mul_nonneg h (sq_nonneg (a-b))]
  · rw [abs_of_nonpos h]
    nlinarith [mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg (a+b))]

theorem controls (W : ι → ι → ℝ) (sym : ∀ i j, W i j = W j i)
    (rows : ∀ i, ∑ j, |W i j| ≤ 1) (p x : ι → ℝ) :
    (∑ i, (p i ^ 2 + x i ^ 2)) ≤ 2 * energy W p x := by
  have row (v : ι → ℝ) :
      (∑ i, ∑ j, |W i j| * v i^2) ≤ ∑ i, v i^2 := by
    apply sum_le_sum
    intro i _
    rw [← Finset.sum_mul]
    exact mul_le_of_le_one_left (sq_nonneg _) (rows i)
  have col : (∑ i, ∑ j, |W i j| * x j^2) ≤ ∑ j, x j^2 := by
    rw [sum_comm]
    apply le_trans _ (row x)
    exact le_of_eq (sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [sym i j])
  have h : 2 * (∑ i, p i * act W x i) ≤ (∑ i, p i^2) + ∑ i, x i^2 := by
    apply le_trans _ (add_le_add (row p) col)
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply sum_le_sum
    intro i _
    rw [← Finset.sum_add_distrib, ← mul_assoc, act, Finset.mul_sum]
    exact sum_le_sum fun j _ => pair_bound _ _ _
  unfold energy
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib]
  linarith

end
end DeepThought.PulseReturn

namespace DeepThought.PulseReturn
noncomputable section
variable {ι : Type*} [Fintype ι]

def evolve (W : ι → ι → ℝ) (s : (ι → ℝ) × (ι → ℝ)) := (s.2,advance W s.1 s.2)

theorem invisible (W : ι → ι → ℝ) (p x : ι → ℝ)
    (hp : act W p = 0) (hx : act W x = 0) (t : ℕ) :
    (evolve W)^[t] (p,x) = (evolve 0)^[t] (p,x) := by
  induction t generalizing p x with
  | zero => rfl
  | succ t ih =>
    have hi : evolve W (p,x) = (x,-p) := by
      change (x,fun i => act W x i - p i) = _
      simp [hx]
      rfl
    have hz : evolve (0 : ι → ι → ℝ) (p,x) = (x,-p) := by
      simp only [evolve, Prod.mk.injEq, true_and]
      funext i
      simp [advance,act]
    have hn : act W (-p) = 0 := by
      funext i
      simpa [act] using congrFun hp i
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply,hi,hz]
    exact ih x (-p) hx hn

end
end DeepThought.PulseReturn

namespace DeepThought.PulseReturn
open Finset ScalarResponse
noncomputable section
variable {n : ℕ}

def sq (x : Fin n → ℝ) := ∑ i, x i ^ 2

def elastic (A B : Link n) (f x y z : Fin n → ℝ) :=
  (sq (x - act A y) + sq (y - act B z) + sq z)/2 - ∑ i, f i * z i

theorem completed (A B : Link n) (f x y z : Fin n → ℝ) :
    elastic A B f x y z + sq f / 2 =
      (sq (x - act A y) + sq (y - act B z) + sq (z - f))/2 := by
  have e : sq (z-f) = sq z - 2 * (∑ i, f i*z i) + sq f := by
    simp only [sq, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [e,elastic]
  ring

theorem sq_zero (x : Fin n → ℝ) : sq x = 0 ↔ x = 0 := by
  constructor
  · intro h
    funext i
    have le : x i ^ 2 ≤ sq x :=
      single_le_sum (f := fun j => x j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
    change x i = 0
    nlinarith
  · rintro rfl
    simp [sq]

theorem optimum (A B : Link n) (f x y z : Fin n → ℝ) :
    -(sq f / 2) ≤ elastic A B f x y z ∧
    (elastic A B f x y z = -(sq f / 2) ↔
      x = act A (act B f) ∧ y = act B f ∧ z = f) := by
  have pos (v : Fin n → ℝ) : 0 ≤ sq v := sum_nonneg fun _ _ => sq_nonneg _
  have a := pos (x-act A y)
  have b := pos (y-act B z)
  have c := pos (z-f)
  have h := completed A B f x y z
  refine ⟨by linarith,?_⟩
  constructor
  · intro he
    have hx := sub_eq_zero.mp ((sq_zero (x-act A y)).mp (by linarith))
    have hy := sub_eq_zero.mp ((sq_zero (y-act B z)).mp (by linarith))
    have hz := sub_eq_zero.mp ((sq_zero (z-f)).mp (by linarith))
    exact ⟨by rw [hx,hy,hz],by rw [hy,hz],hz⟩
  · rintro ⟨rfl,rfl,rfl⟩
    simp only [sub_self, (sq_zero _).mpr rfl] at h
    linarith

def launch (f : Fin n → ℝ) (v : Fin 3 × Fin n) : ℝ :=
  if v.1 = 2 then f v.2 else 0

theorem two_steps (A B C : Link n) (f : Fin n → ℝ) (i : Fin n) :
    advance (edge A B C) (launch f) (advance (edge A B C) 0 (launch f)) (0,i)
      = act A (act B f) i := by
  simp only [advance,act,Fintype.sum_prod_type,Fin.sum_univ_succ]
  simp [edge,launch]

theorem same_response (A B C : Link n) (f x y z : Fin n → ℝ)
    (h : elastic A B f x y z = -(sq f / 2)) (i : Fin n) :
    advance (edge A B C) (launch f) (advance (edge A B C) 0 (launch f)) (0,i)
      = x i := by
  rw [two_steps, ((optimum A B f x y z).2.mp h).1]

end
end DeepThought.PulseReturn
