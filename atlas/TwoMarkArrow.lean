import Mathlib

namespace DeepThought.TwoMarkArrow
open Finset Module Polynomial
noncomputable section

abbrev Block := Matrix (Fin 2) (Fin 2) ℝ

-- A visit at each listed time. Intermediate times are unconstrained.
variable (B : ℕ → Block)

def chain (gaps : List ℕ) : Block := (gaps.map B).prod
def hits (gaps : List ℕ) : ℝ := chain B gaps 0 0

theorem prepend (i : ℕ) (l : List ℕ) : chain B (i :: l) = B i * chain B l := by
  simp [chain]

theorem rev_prepend (i : ℕ) (l : List ℕ) :
    chain B (i :: l).reverse = chain B l.reverse * B i := by
  simp [chain]

theorem triple (i j : ℕ) :
    hits B [i,j] = hits B [j,i] ↔ B i 0 1 * B j 1 0 = B j 0 1 * B i 1 0 := by
  simp only [hits,chain,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
    mul_one,Matrix.mul_apply,Fin.sum_univ_two]
  rw [mul_comm (B i 0 0)]
  exact add_right_inj _

-- Only gaps fitting into the same observation window have to be compared.
theorem reverse_chain (w : ℕ)
    (test : ∀ i j, i + j ≤ w → hits B [i,j] = hits B [j,i])
    (l : List ℕ) (fits : l.sum ≤ w) :
    chain B l 0 0 = chain B l.reverse 0 0 ∧
    ∀ i, i + l.sum ≤ w →
      B i 0 1 * chain B l 1 0 = chain B l.reverse 0 1 * B i 1 0 := by
  induction l with
  | nil => simp [chain]
  | cons j l ih =>
    simp only [List.sum_cons] at fits ⊢
    obtain ⟨eq,aux⟩ := ih (by omega)
    rw [prepend,rev_prepend]
    constructor
    · simp only [Matrix.mul_apply,Fin.sum_univ_two,eq]
      rw [aux j fits]
      ring
    · intro i h
      have e := (triple B i j).mp (test i j (by omega))
      have a := aux i (by omega)
      simp only [Matrix.mul_apply,Fin.sum_univ_two,eq]
      linear_combination (chain B l.reverse 0 0) * e + (B j 1 1) * a

theorem finite_window (w : ℕ) :
    (∀ l : List ℕ, l.sum ≤ w → hits B l = hits B l.reverse) ↔
    (∀ i j, i + j ≤ w → hits B [i,j] = hits B [j,i]) := by
  constructor
  · intro h i j fit
    simpa using h [i,j] (by simpa using fit)
  · intro test l fit
    exact (reverse_chain B w test l fit).1

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

-- The centred operator has dimension n−1. Every off-diagonal response
-- at a later lag is the same linear combination of the first n−1 lags.
theorem powers (T : Module.End ℝ V) (pos : 0 < finrank ℝ V) (k : ℕ) :
    ∃ c : ℕ → ℝ, T ^ k = ∑ i ∈ range (finrank ℝ V), c i • T ^ i := by
  have h : T.charpoly ≠ 1 := by
    intro e
    have d := T.charpoly_natDegree
    rw [e,natDegree_one] at d
    omega
  let q := (X ^ k : ℝ[X]) %ₘ T.charpoly
  have lt : q.natDegree < finrank ℝ V := by
    rw [← T.charpoly_natDegree]
    exact natDegree_modByMonic_lt _ T.charpoly_monic h
  refine ⟨q.coeff, ?_⟩
  rw [← aeval_eq_sum_range' lt T]
  unfold q
  rw [aeval_modByMonic_eq_self_of_root T.aeval_self_charpoly,aeval_X_pow]

def linearLags (d : ℕ) := ∀ k : ℕ, ∃ c : ℕ → ℝ,
  B k 0 1 = ∑ i ∈ range d, c i * B i 0 1 ∧
  B k 1 0 = ∑ i ∈ range d, c i * B i 1 0

theorem finite_test (d : ℕ) (lags : linearLags B d)
    (test : ∀ i j, 0 < i → i < j → j < d → hits B [i,j] = hits B [j,i])
    (zero01 : B 0 0 1 = 0) (zero10 : B 0 1 0 = 0) :
    ∀ l : List ℕ, hits B l = hits B l.reverse := by
  have base (i j : ℕ) (hi : i < d) (hj : j < d) :
      B i 0 1 * B j 1 0 = B j 0 1 * B i 1 0 := by
    by_cases a : i = 0
    · simp [a,zero01,zero10]
    by_cases b : j = 0
    · simp [b,zero01,zero10]
    rcases lt_trichotomy i j with h|h|h
    · exact (triple B i j).mp (test i j (by omega) h hj)
    · rw [h]
    · exact ((triple B j i).mp (test j i (by omega) h hi)).symm
  have extend (i j : ℕ) (hi : i < d) :
      B i 0 1 * B j 1 0 = B j 0 1 * B i 1 0 := by
    obtain ⟨c,a,b⟩ := lags j
    rw [a,b,mul_sum,sum_mul]
    refine sum_congr rfl fun k hk => ?_
    linear_combination c k * base i k hi (mem_range.mp hk)
  intro l
  apply (finite_window B l.sum).mpr _ l le_rfl
  intro i j _
  apply (triple B i j).mpr
  obtain ⟨c,a,b⟩ := lags i
  rw [a,b,sum_mul,mul_sum]
  refine sum_congr rfl fun k hk => ?_
  linear_combination c k * extend k j (mem_range.mp hk)

-- V is the space of functions of the hidden state. T advances a test
-- function and mean averages under the stationary distribution.
-- The lit subspace has basis u (indicator) and v (mean-zero contrast).
structure Reader (E : Type*) [AddCommGroup E] [Module ℝ E] where
  T : Module.End ℝ E
  unit : E
  mean : E →ₗ[ℝ] ℝ
  u : E
  v : E
  f : E →ₗ[ℝ] ℝ
  g : E →ₗ[ℝ] ℝ
  steady : T unit = unit
  stat : ∀ x, mean (T x) = mean x
  norm : mean unit = 1
  lit : mean u ≠ 0
  contrast : mean v = 0
  fu : f u = 1
  fv : f v = 0
  gu : g u = 0
  gv : g v = 1
  f1 : f unit = 1
  g1 : g unit = 0

variable (R : Reader V)
def block (i : ℕ) : Block :=
  !![R.f ((R.T ^ i) R.u), R.f ((R.T ^ i) R.v);
     R.g ((R.T ^ i) R.u), R.g ((R.T ^ i) R.v)]

section
omit [FiniteDimensional ℝ V]
theorem stable (k : ℕ) : (R.T ^ k) R.unit = R.unit := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', mul_apply_eq_comp,ih,R.steady]

def centred : Module.End ℝ (LinearMap.ker R.mean) :=
  R.T.restrict (fun x h => by
    rw [LinearMap.mem_ker,R.stat]
    exact h)

theorem centred_pow (k : ℕ) (x : LinearMap.ker R.mean) :
    ((centred R ^ k) x : LinearMap.ker R.mean).val = (R.T ^ k) x.val := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ',pow_succ' R.T,mul_apply_eq_comp,mul_apply_eq_comp]
    exact congrArg R.T ih
end

theorem centred_dim : finrank ℝ (LinearMap.ker R.mean) + 1 = finrank ℝ V := by
  have h := R.mean.finrank_range_add_finrank_ker
  have e : R.mean.range = ⊤ :=
    LinearMap.range_eq_top.mpr fun y => ⟨y • R.unit, by simp [R.norm]⟩
  rw [e] at h
  simpa [add_comm] using h

theorem lags_of_reader (dim : 1 < finrank ℝ V) :
    linearLags (block R) (finrank ℝ V - 1) := by
  intro k
  have d := centred_dim R
  obtain ⟨c,h⟩ := powers (centred R) (by omega) k
  have act (x : V) (hx : R.mean x = 0) (l : V →ₗ[ℝ] ℝ) :
      l ((R.T ^ k) x) = ∑ i ∈ range (finrank ℝ V - 1), c i * l ((R.T ^ i) x) := by
    let y : LinearMap.ker R.mean := ⟨x,hx⟩
    let q := l.comp (LinearMap.ker R.mean).subtype
    have e (i : ℕ) : q ((centred R ^ i) y) = l ((R.T ^ i) x) :=
      congrArg l (centred_pow R i y)
    rw [← e,h,LinearMap.sum_apply,map_sum,show finrank ℝ V - 1 =
        finrank ℝ (LinearMap.ker R.mean) by omega]
    exact sum_congr rfl fun i _ => by rw [LinearMap.smul_apply,map_smul,e,smul_eq_mul]
  refine ⟨c,act R.v R.contrast R.f,?_⟩
  change R.g ((R.T ^ k) R.u) = ∑ i ∈ range (finrank ℝ V - 1), c i * R.g ((R.T ^ i) R.u)
  simpa only [map_sub,map_smul,stable,R.g1,smul_zero,sub_zero] using
    act (R.u - R.mean R.u • R.unit) (by simp [R.norm]) R.g

theorem bounded_gaps (dim : 1 < finrank ℝ V)
    (test : ∀ i j, 0 < i → i < j → j ≤ finrank ℝ V - 2 →
      hits (block R) [i,j] = hits (block R) [j,i]) :
    ∀ l : List ℕ, hits (block R) l = hits (block R) l.reverse := by
  apply finite_test _ _ (lags_of_reader R dim)
  · exact fun i j a b c => test i j a b (by omega)
  · exact R.fv
  · exact R.gu

end
end DeepThought.TwoMarkArrow
