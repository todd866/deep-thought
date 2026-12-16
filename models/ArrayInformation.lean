import ArrayRoute
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Tactic.FieldSimp

/-! Fisher information for a two-preparation experiment. The parameter
is the probability of selecting the second start on a fresh trial. -/
namespace DeepThought.ArrayInformation
open ArrayClock ArraySampling ArrayRoute Function
noncomputable section
open scoped Classical

variable {X Y : Type*}

/-- The pushforward through a deterministic instrument. -/
def mass (f : X → Y) (a b : X) (y : Y) (p : ℝ) :=
  (if y = f a then 1-p else 0) + (if y = f b then p else 0)

theorem total [Fintype Y] (f : X → Y) (a b : X) (p : ℝ) :
    ∑ y, mass f a b y p = 1 := by
  simp [mass,Finset.sum_add_distrib]

theorem positive (f : X → Y) (a b : X) (y : Y) {p : ℝ} (lo : 0 < p) (hi : p < 1) :
    0 ≤ mass f a b y p := by
  unfold mass
  split <;> split <;> simp [lo.le,sub_nonneg.mpr hi.le]

/-- At interior p, zero-mass outcomes are impossible throughout the
family. Lean's division by zero gives these terms contribution zero. -/
def information [Fintype Y] (f : X → Y) (a b : X) (p : ℝ) :=
  ∑ y, (deriv (mass f a b y) p)^2 / mass f a b y p

theorem lost [Fintype Y] (f : X → Y) {a b : X} (e : f a = f b) (p : ℝ) :
    information f a b p = 0 := by
  have constant (y : Y) : mass f a b y = fun _ => if y = f b then 1 else 0 := by
    funext q
    by_cases h : y = f b <;> simp [mass,e,h]
  simp [information,constant]

theorem retained [Fintype Y] (f : X → Y) {a b : X} (e : f a ≠ f b)
    {p : ℝ} (lo : 0 < p) (hi : p < 1) :
    information f a b p = 1 / (p * (1-p)) := by
  have term (y : Y) : (deriv (mass f a b y) p)^2 / mass f a b y p =
      (if y = f a then 1/(1-p) else 0) + (if y = f b then 1/p else 0) := by
    by_cases ha : y = f a
    · have hb := ne_of_eq_of_ne ha e
      have eq : mass f a b y = fun q => 1-q := by funext q; simp [mass,ha,e]
      rw [eq, ite_eq_left ha, ite_eq_right hb]
      simp
    · by_cases hb : y = f b
      · have eq : mass f a b y = fun q => q := by funext q; simp [mass,hb,e.symm]
        rw [eq,ite_eq_right ha,ite_eq_left hb]
        simp
      · simp [mass,ha,hb]
  unfold information
  simp_rw [term]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  have pos := sub_pos.mpr hi
  field_simp
  ring

/-- For any first preparation and a split clock, one second preparation
hides its mixture weight from every long fixed-site record. Moving the
sensor retains the full Bernoulli information on the same ticks. -/
theorem contrast {n : ℕ} (d : Equiv.Perm (Fin n)) (i : Fin n)
    (len : minimalPeriod d i = n) (m : ℕ) (split : 1 < n.gcd (2^m)) (x : State n) :
    ∃ y, x ≠ y ∧
      (∀ t ≥ 2 * (n / n.gcd (2^m)), ∀ p : ℝ,
        information (samples d i m t) x y p = 0) ∧
      (∀ p : ℝ, 0 < p → p < 1 → information (route d i m) x y p = 1 / (p * (1-p))) := by
  let T := 2 * (n / n.gcd (2^m))
  have shorter := Nat.div_lt_self (show 0 < n from Nat.zero_lt_of_lt i.isLt) split
  have size := ArraySampling.count d i m T (by rw [len]) x
  rw [len] at size
  have many : 1 < Nat.card {y // samples d i m T y = samples d i m T x} := by
    rw [size]
    exact one_lt_pow₀ (by decide) (by omega)
  have rich := Finite.one_lt_card_iff_nontrivial.mp many
  obtain ⟨a,b,ne⟩ := rich.exists_pair_ne
  obtain ⟨y,neq,eq⟩ : ∃ y, x ≠ y ∧ samples d i m T y = samples d i m T x := by
    by_cases ha : x = a.val
    · exact ⟨b.val,fun hb => ne (Subtype.ext (ha.symm.trans hb)),b.property⟩
    · exact ⟨a.val,ha,a.property⟩
  refine ⟨y,neq,?_,fun _ lo hi => retained _ ((mobile d i len m).1.ne neq) lo hi⟩
  intro t ht p
  apply lost
  rw [ArraySampling.exact d i m t (by rwa [len])]
  exact (ArraySampling.exact d i m T (by rw [len]) x y).mp eq.symm

end
end DeepThought.ArrayInformation
