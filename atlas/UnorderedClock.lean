import Mathlib
namespace DeepThought.UnorderedClock

-- Lengths may be irregular. Only the spacing and the observed dissimilarities are used.
variable {I : Type*}

def middle (D : I → I → ℝ) (a b c : I) : Prop :=
  D a b < D a c ∧ D b c < D a c

def fits (D : I → I → ℝ) (t : I → ℝ) (e : ℝ) : Prop :=
  ∀ i j, |D i j - (|t i - t j|)| ≤ 2*e

def spaced (t : I → ℝ) (e : ℝ) : Prop :=
  ∀ i j, i ≠ j → 4*e < |t i - t j|

theorem middleOf (D : I → I → ℝ) (t : I → ℝ) (e : ℝ) (fit : fits D t e)
    (gap : spaced t e) (a b c : I) (hab : t a < t b) (hbc : t b < t c) :
    middle D a b c := by
  have ab := abs_le.mp (fit a b)
  have ac := abs_le.mp (fit a c)
  have bc := abs_le.mp (fit b c)
  have x := gap a b (fun h => hab.ne (congrArg t h))
  have y := gap b c (fun h => hbc.ne (congrArg t h))
  rw [abs_of_neg (sub_neg.mpr hab)] at ab x
  rw [abs_of_neg (sub_neg.mpr hbc)] at bc y
  rw [abs_of_neg (sub_neg.mpr (hab.trans hbc))] at ac
  constructor <;> linarith

theorem recover (D : I → I → ℝ) (t : I → ℝ) (e : ℝ) (_he : 0 ≤ e)
    (fit : fits D t e) (gap : spaced t e) (a i j : I)
    (lo : ∀ x, t a ≤ t x) : D a i < D a j ↔ t i < t j := by
  have hi := abs_le.mp (fit a i)
  have hj := abs_le.mp (fit a j)
  rw [abs_of_nonpos (sub_nonpos.mpr (lo i))] at hi
  rw [abs_of_nonpos (sub_nonpos.mpr (lo j))] at hj
  by_cases h : i = j
  · subst j; simp
  have sep := lt_abs.mp (gap i j h)
  rcases sep with h | h <;> constructor <;> intro u <;> linarith

theorem diameter (D : I → I → ℝ) (t : I → ℝ) (e : ℝ) (_he : 0 ≤ e)
    (fit : fits D t e) (gap : spaced t e) (a b i j : I)
    (lo : ∀ x, t a ≤ t x) (hi : ∀ x, t x ≤ t b)
    (ord : t i ≤ t j) (other : i ≠ a ∨ j ≠ b) : D i j < D a b := by
  have x := abs_le.mp (fit a b)
  have y := abs_le.mp (fit i j)
  rw [abs_of_nonpos (sub_nonpos.mpr (lo b))] at x
  rw [abs_of_nonpos (sub_nonpos.mpr ord)] at y
  rcases other with h | h
  · have u := gap i a h
    rw [abs_of_nonneg (sub_nonneg.mpr (lo i))] at u
    linarith [hi j]
  · have u := gap j b h
    rw [abs_of_nonpos (sub_nonpos.mpr (hi j))] at u
    linarith [lo i]

theorem reverse (D : I → I → ℝ) (t : I → ℝ) (e : ℝ) (fit : fits D t e) :
    fits D (fun i => -t i) e := by
  intro i j
  simp only [neg_sub_neg, abs_sub_comm (t j) (t i)]
  exact fit i j
end DeepThought.UnorderedClock

namespace DeepThought.UnorderedClock
open Finset
variable {J : Type} [Fintype J]

def diff (x y : Bool) : ℝ := if x = y then 0 else 1
def dist (x y : J → Bool) := ∑ j, diff (x j) (y j)

theorem chain (x y z : J → Bool) (once : ∀ j, x j = y j ∨ y j = z j) :
    dist x z = dist x y + dist y z := by
  unfold dist
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rcases once j with h|h <;> simp [h,diff]

theorem perturb (x y u v : J → Bool) (e : ℝ)
    (hx : dist x u ≤ e) (hy : dist y v ≤ e) :
    |dist u v - dist x y| ≤ 2*e := by
  have step (a b c d : Bool) : |diff c d - diff a b| ≤ diff a c + diff b d := by
    cases a <;> cases b <;> cases c <;> cases d <;> norm_num [diff]
  unfold dist at *
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (fun i _ => step (x i) (y i) (u i) (v i))).trans ?_
  rw [sum_add_distrib]
  linarith

theorem polarity (x u : J → Bool) (e : ℝ) (h : dist x u ≤ e) :
    |dist (fun _ => false) x - dist (fun _ => false) u| ≤ e := by
  have step (a b : Bool) : |diff false a - diff false b| ≤ diff a b := by
    cases a <;> cases b <;> norm_num [diff]
  unfold dist at *
  rw [← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans
    ((sum_le_sum (fun i _ => step (x i) (u i))).trans h)

end DeepThought.UnorderedClock

namespace DeepThought.UnorderedClock
variable {I : Type*}

-- A single anchor must work across the entire collection.
theorem anchor (D : I → I → ℝ) (a : I)
    (h : ∀ i j, D a i + D i j = D a j ∨ D a j + D i j = D a i)
    (pos : ∀ i j, 0 ≤ D i j) (i j : I) :
    D i j = |D a i - D a j| := by
  rcases h i j with e|e
  · rw [abs_of_nonpos (by linarith [pos i j] : D a i - D a j ≤ 0)]
    linarith
  · rw [abs_of_nonneg (by linarith [pos i j] : 0 ≤ D a i - D a j)]
    linarith
end DeepThought.UnorderedClock
