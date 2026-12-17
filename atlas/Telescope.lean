import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace DeepThought.Telescope

/-- Winding one at the powers of two, zero at all other seams. -/
noncomputable def pulse (i : ℕ) : ℤ := by
  classical
  exact if ∃ k : ℕ, i = 2^k then 1 else 0

private theorem onPulse (k : ℕ) : pulse (2^k) = 1 := by
  classical
  simp [pulse]

private theorem offPulse {i k : ℕ} (h : 2^k < i) (g : i < 2^(k+1)) :
    pulse i = 0 := by
  classical
  have no : ¬∃ j : ℕ, i = 2^j := by
    rintro ⟨j,rfl⟩
    rcases le_or_gt j k with l|l
    · exact h.not_ge (Nat.pow_le_pow_right (by decide) l)
    · exact g.not_ge (Nat.pow_le_pow_right (by decide) l)
  simp [pulse,no]

/-- Choose a terminal winding freely, then extend backwards through any finite run. -/
theorem finite (b : ℕ → ℤ) (n : ℕ) (v : ℤ) :
    ∃ x : ℕ → ℤ, x n = v ∧ ∀ i < n, x i = b i + 2*x (i+1) := by
  induction n generalizing v with
  | zero => exact ⟨fun _ => v,rfl,by intro i h; omega⟩
  | succ n ih =>
    obtain ⟨x,term,ok⟩ := ih (b n + 2*v)
    refine ⟨fun i => if i = n+1 then v else x i, by simp, ?_⟩
    intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with e|l
    · subst i; simp [term]
    · simpa only [ite_eq_right (show i ≠ n+1 by omega), ite_eq_right (show i+1 ≠ n+1 by omega)] using ok i l

theorem fields (K : Type) [Field K] (b : ℕ → K) :
    ∃ x : ℕ → K, ∀ i, x i = b i + 2*x (i+1) := by
  by_cases h : (2:K) = 0
  · exact ⟨b,by simp [h]⟩
  let x : ℕ → K := Nat.rec 0 (fun i t => (t-b i)/2)
  refine ⟨x,fun i => ?_⟩
  change x i = b i + 2*((x i - b i)/2)
  rw [mul_div_cancel₀ _ h,add_sub_cancel]

private theorem gap (x : ℕ → ℤ) (i m : ℕ)
    (e : ∀ j < m, x (i+j) = 2*x (i+j+1)) :
    x i = 2^m*x (i+m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ih (fun j hj => e j (by omega)),e m (by omega),pow_succ,mul_assoc,Nat.add_assoc]

/-- Even multiplying every transition winding by a positive sheet count cannot help. -/
theorem noFiniteDegree (d : ℤ) (hd : 0 < d) :
    ¬∃ x : ℕ → ℤ, ∀ i, x i = d*pulse i + 2*x (i+1) := by
  classical
  rintro ⟨x,h⟩
  let B := |x 0|+d
  have bound (i : ℕ) : -B ≤ x i ∧ x i ≤ B := by
    induction i with
    | zero =>
      unfold B
      constructor <;> linarith [le_abs_self (x 0),neg_le_abs (x 0)]
    | succ i ih =>
      have e := h i
      have hab := abs_nonneg (x 0)
      unfold pulse at e
      split at e <;> simp only [mul_one,mul_zero] at e <;> unfold B at * <;> omega
  let m := B.toNat+1
  have big : B < (2:ℤ)^m := by
    have u : (m:ℤ) < (2:ℤ)^m := by exact_mod_cast (Nat.lt_two_pow_self (n := m))
    unfold m at *
    omega
  have vanish (k : ℕ) (hk : m ≤ k) : x (2^k+1) = 0 := by
    have len := Nat.lt_two_pow_self (n := k)
    have e := gap x (2^k+1) m (by
      intro j hj
      have t := h (2^k+1+j)
      rw [offPulse (k := k) (by omega) (by rw [pow_succ]; omega), mul_zero,zero_add] at t
      exact t)
    have bounds := bound (2^k+1)
    generalize x (2^k+1+m) = y at e
    rcases lt_trichotomy y 0 with l|l|l
    · nlinarith [mul_le_mul_of_nonneg_left (show y ≤ -1 by omega)
        (show 0 ≤ (2:ℤ)^m by positivity)]
    · rw [e,l,mul_zero]
    · nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ y by omega)
        (show 0 ≤ (2:ℤ)^m by positivity)]
  have propagate (j : ℕ) (hj : 2^m+1 ≤ j) (gj : j ≤ 2^(m+1)) : x j = 0 := by
    induction j, hj using Nat.le_induction with
    | base => exact vanish m le_rfl
    | succ j hj ih =>
      have e := h j
      rw [offPulse (k := m) (by omega) (by omega),mul_zero,ih (by omega)] at e
      omega
  have e := h (2^(m+1))
  rw [onPulse, vanish (m+1) (by omega),
    propagate (2^(m+1)) (Nat.pow_lt_pow_right (by decide) m.lt_succ_self) le_rfl] at e
  omega

end DeepThought.Telescope

namespace DeepThought.Telescope

private theorem descend {R : Type} [CommRing R] (b : ℕ → R) (n : ℕ)
    (x : ℕ → R) (h : ∀ i, 2^n*x i = 2^n*(b i + 2*x (i+1))) :
    ∃ y : ℕ → R, ∀ i, y i = b i + 2*y (i+1) := by
  induction n generalizing x with
  | zero => exact ⟨x,by simpa using h⟩
  | succ n ih =>
    apply ih (fun i => b i + 2*x (i+1))
    intro i
    have e := h (i+1)
    rw [pow_succ] at e
    linear_combination e

theorem finiteRing (R : Type) [CommRing R] [Finite R] (b : ℕ → R) :
    ∃ x : ℕ → R, ∀ i, x i = b i + 2*x (i+1) := by
  obtain ⟨i,j,ne,eq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => (2:R)^n)
  have rep : ∃ n : ℕ, ∃ r : R, 2^n*2*r = 2^n := by
    have aux (u v : ℕ) (lt : u < v) (e : (2:R)^u = 2^v) :
        ∃ r : R, (2:R)^u*2*r = 2^u := by
      refine ⟨2^(v-(u+1)),?_⟩
      rw [← pow_succ,← pow_add,Nat.add_sub_of_le lt,e]
    rcases ne.lt_or_gt with lt|gt
    · exact ⟨i,aux i j lt eq⟩
    · exact ⟨j,aux j i gt eq.symm⟩
  obtain ⟨n,r,fac⟩ := rep
  let x : ℕ → R := Nat.rec 0 (fun k t => r*(t-b k))
  apply descend b n x
  intro k
  change 2^n*x k = 2^n*(b k + 2*(r*(x k - b k)))
  linear_combination (b k - x k) * fac

end DeepThought.Telescope

namespace DeepThought.Telescope

/-- No choice of integer windings can confine all defects to an initial segment. -/
theorem lateDefect (d : ℤ) (hd : 0 < d) (x : ℕ → ℤ) (n : ℕ) :
    ∃ i ≥ n, x i ≠ d*pulse i + 2*x (i+1) := by
  by_contra! tail
  obtain ⟨y,yn,good⟩ := finite (fun i => d*pulse i) n (x n)
  apply noFiniteDegree d hd
  refine ⟨fun j => if j < n then y j else x j,?_⟩
  intro i
  by_cases less : i < n
  · simp only [ite_eq_left less]
    split
    · exact good i less
    · have eq : i+1=n := by omega
      simpa only [eq,yn] using good i less
  · simp only [ite_eq_right less,ite_eq_right (show ¬i+1 < n by omega)]
    exact tail i (by omega)

end DeepThought.Telescope
