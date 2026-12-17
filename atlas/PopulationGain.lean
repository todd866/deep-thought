import TwinDetune
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace DeepThought.PopulationGain
open Real Finset
noncomputable section
variable {n : ℕ}

def C (a : Fin n → ℝ) := 1 + (∑ i, cos (a i))/(n:ℝ)
def J (a v : Fin n → ℝ) := ∑ i, -sin (a i)*v i
def P (v : Fin n → ℝ) := ∑ i, v i ^ 2
def variance (a : Fin n → ℝ) := ∑ i, (cos (a i)-(C a-1))^2

theorem normalized (a : Fin n → ℝ) :
    CollectiveReadout.gain (1/(4*n)) (fun i => cos (a i)) = C a := by
  unfold CollectiveReadout.gain C
  by_cases h : (n:ℝ) = 0
  · simp [h]
  field_simp

theorem moment (hn : 0 < n) (a : Fin n → ℝ) :
    (∑ i, (-sin (a i))^2) + variance a = n*C a*(2-C a) := by
  have h : (∑ i, cos (a i)) = (C a-1)*n := by
    unfold C
    have p : 0 < (n:ℝ) := by exact_mod_cast hn
    field_simp
    ring
  unfold variance
  rw [← sum_add_distrib]
  calc
    _ = ∑ i, ((1+(C a-1)^2) - cos (a i)*(2*(C a-1))) := by
      apply sum_congr rfl
      intro i _
      linarith [sin_sq_add_cos_sq (a i)]
    _ = _ := by
      rw [sum_sub_distrib,← Finset.sum_mul,h,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      ring

theorem ceiling (hn : 0 < n) (a v : Fin n → ℝ) :
    J a v ^ 2 + variance a * P v ≤ n*C a*(2-C a)*P v := by
  rw [← moment hn a,add_mul]
  exact add_le_add_left (Finset.sum_mul_sq_le_sq_mul_sq univ (fun i => -sin (a i)) v) _

structure Flow (n : ℕ) where
  a : ℝ → Fin n → ℝ
  v : ℝ → Fin n → ℝ
  da : ∀ t i, HasDerivAt (fun u => a u i) (v t i) t
  dv : ∀ t i, HasDerivAt (fun u => v u i) (-C (a t)*sin (a t i)) t

theorem gain_rate (s : Flow n) (t : ℝ) :
    HasDerivAt (fun u => C (s.a u)) (J (s.a t) (s.v t)/n) t := by
  have d := HasDerivAt.fun_sum (u := univ)
    (A := fun i x => cos (s.a x i)) (fun i _ => (s.da t i).cos)
  exact (d.div_const (n:ℝ)).const_add 1

theorem kinetic_rate (s : Flow n) (t : ℝ) :
    HasDerivAt (fun u => P (s.v u)) (2*C (s.a t)*J (s.a t) (s.v t)) t := by
  unfold J
  rw [Finset.mul_sum]
  apply HasDerivAt.fun_sum
  intro i _
  convert (s.dv t i).pow 2 using 1
  · norm_num
    ring

theorem invariant (hn : 0 < n) (s : Flow n) (t : ℝ) :
    P (s.v t)-n*C (s.a t)^2 = P (s.v 0)-n*C (s.a 0)^2 := by
  have p : 0 < (n:ℝ) := by exact_mod_cast hn
  let f := fun x => P (s.v x)-n*C (s.a x)^2
  have d (x : ℝ) : HasDerivAt f 0 x := by
    convert (kinetic_rate s x).sub (((gain_rate s x).pow 2).const_mul (n:ℝ)) using 1
    · norm_num
      field_simp
      ring
  exact is_const_of_deriv_eq_zero (fun x => (d x).differentiableAt) (fun x => (d x).deriv) t 0

theorem critical (hn : 0 < n) (s : Flow n)
    (init : P (s.v 0) = n*C (s.a 0)^2) (t : ℝ) :
    (J (s.a t) (s.v t)/n)^2 + variance (s.a t)/n*C (s.a t)^2 ≤
      C (s.a t)^3*(2-C (s.a t)) := by
  have p : 0 < (n:ℝ) := by exact_mod_cast hn
  have h := ceiling hn (s.a t) (s.v t)
  rw [show P (s.v t) = n*C (s.a t)^2 by linarith [invariant hn s t]] at h
  field_simp
  linarith

theorem strict (hn : 0 < n) (s : Flow n)
    (init : P (s.v 0) = n*C (s.a 0)^2) (t : ℝ)
    (spread : 0 < variance (s.a t)) (active : C (s.a t) ≠ 0) :
    (J (s.a t) (s.v t)/n)^2 < C (s.a t)^3*(2-C (s.a t)) := by
  have p : 0 < variance (s.a t)/n*C (s.a t)^2 := by positivity
  linarith [critical hn s init t]

theorem range_gain (hn : 0 < n) (a : Fin n → ℝ) : 0 ≤ C a ∧ C a ≤ 2 := by
  have p : 0 < (n:ℝ) := by exact_mod_cast hn
  have l : ∑ _i : Fin n, (-1:ℝ) ≤ ∑ i, cos (a i) :=
    sum_le_sum fun i _ => neg_one_le_cos (a i)
  have h : ∑ i, cos (a i) ≤ ∑ _i : Fin n, (1:ℝ) :=
    sum_le_sum fun i _ => cos_le_one (a i)
  simp at l h
  unfold C
  constructor <;> field_simp <;> linarith

def skew (a v : Fin n → ℝ) :=
  ∑ i, ∑ j, ((-sin (a i))*v j - (-sin (a j))*v i)^2

theorem lagrange (a v : Fin n → ℝ) :
    skew a v = 2*((∑ i, (-sin (a i))^2)*P v - J a v^2) := by
  have row (i : Fin n) :
      (∑ j, ((-sin (a i))*v j - (-sin (a j))*v i)^2) =
        (-sin (a i))^2*P v + v i^2*(∑ j, (-sin (a j))^2) -
        (-sin (a i)*v i)*(2*J a v) := by
    unfold P J
    simp only [Finset.mul_sum,← sum_add_distrib,← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    ring
  unfold skew
  simp_rw [row]
  rw [sum_sub_distrib,sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul,← Finset.sum_mul]
  unfold P J
  ring

theorem defect (hn : 0 < n) (s : Flow n)
    (init : P (s.v 0) = n*C (s.a 0)^2) (t : ℝ) :
    C (s.a t)^3*(2-C (s.a t)) - (J (s.a t) (s.v t)/n)^2 =
    C (s.a t)^2*(variance (s.a t)/n) + skew (s.a t) (s.v t)/(2*(n:ℝ)^2) := by
  have p : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [lagrange,show P (s.v t) = n*C (s.a t)^2 by linarith [invariant hn s t],
    show (∑ i, (-sin (s.a t i))^2) = n*C (s.a t)*(2-C (s.a t))-variance (s.a t)
      from eq_sub_of_add_eq (moment hn (s.a t))]
  field_simp
  ring

end
end DeepThought.PopulationGain
