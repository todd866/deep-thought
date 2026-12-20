import Mathlib

namespace DeepThought.LagContrast
noncomputable section

def response (r : ℝ) (u : List ℝ) := u.foldl (fun x a => r*x+a) 0
def block (s : ℝ) := [s,s,-s,-s,0]
def alternating (s : ℝ) := [s,-s,s,-s,0]
def splitPair (s : ℝ) := [s,-s,-s,s,0]
def gap (r : ℝ) := |response r (block 1)| - |response r (alternating 1)|

theorem sameBag (s : ℝ) : (block s).Perm (alternating s) ∧
    (alternating s).Perm (splitPair s) := by
  exact ⟨.cons _ (.swap _ _ _),.cons _ (.cons _ (.swap _ _ _))⟩

theorem snapshots (n : ℕ) :
    [(block 1)[n]?,(block (-1))[n]?].Perm
    [(alternating 1)[n]?,(alternating (-1))[n]?] := by
  by_cases h : n < 5
  · interval_cases n <;> norm_num [block,alternating] <;> exact .swap _ _ _
  · have a (s : ℝ) : (block s)[n]? = none := List.getElem?_eq_none (by simp [block]; omega)
    have b (s : ℝ) : (alternating s)[n]? = none := List.getElem?_eq_none (by simp [alternating]; omega)
    simp [a,b]

theorem factor (r s : ℝ) :
    response r (block s) = -s*r*(1-r)*(1+r)^2 ∧
    response r (alternating s) = -s*r*(1-r)*(1+r^2) ∧
    response r (splitPair s) = s*r*(1-r)^2*(1+r) := by
  simp [block,alternating,splitPair,response]
  constructor
  · ring
  · constructor <;> ring

theorem formula (r : ℝ) (lo : 0 ≤ r) (hi : r ≤ 1) :
    gap r = 2*r^2*(1-r) := by
  have h : 0 ≤ 1-r := by linarith
  rw [gap,(factor r 1).1,(factor r 1).2.1,
    abs_of_nonpos (by have := mul_nonneg (mul_nonneg lo h) (sq_nonneg (1+r)); linarith),
    abs_of_nonpos (by have := mul_nonneg (mul_nonneg lo h) (show 0 ≤ 1+r^2 by positivity); linarith)]
  ring

theorem strict (r : ℝ) (lo : 0 < r) (hi : r < 1) : 0 < gap r := by
  rw [formula r lo.le hi.le]
  have := sub_pos.mpr hi
  positivity

theorem peak (r : ℝ) (lo : 0 ≤ r) (hi : r ≤ 1) :
    gap r ≤ 8/27 ∧ (gap r = 8/27 ↔ r = 2/3) := by
  have e : 8/27 - gap r = (r-2/3)^2 * (2*r+2/3) := by
    rw [formula r lo hi]
    ring
  have pos : 0 < 2*r+2/3 := by linarith
  constructor
  · linarith [mul_nonneg (sq_nonneg (r-2/3)) pos.le]
  · constructor
    · intro h
      by_contra hn
      linarith [mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hn)) pos]
    · intro h
      rw [formula r lo hi,h]
      norm_num

def weightedGap (r : ℝ) :=
  |response r (block (1-r))| - |response r (alternating (1-r))|

theorem scale (r s : ℝ) :
    |response r (block s)| - |response r (alternating s)| = |s| * gap r := by
  have a : response r (block s) = s * response r (block 1) := by
    rw [(factor r s).1,(factor r 1).1]; ring
  have b : response r (alternating s) = s * response r (alternating 1) := by
    rw [(factor r s).2.1,(factor r 1).2.1]; ring
  rw [a,b,abs_mul,abs_mul,gap,mul_sub]

theorem weighted (r : ℝ) (lo : 0 ≤ r) (hi : r ≤ 1) :
    weightedGap r = 2*(r*(1-r))^2 := by
  rw [weightedGap,scale,formula r lo hi,abs_of_nonneg (sub_nonneg.mpr hi)]
  ring

theorem weightedPeak (r : ℝ) (lo : 0 ≤ r) (hi : r ≤ 1) :
    weightedGap r ≤ 1/8 ∧ (weightedGap r = 1/8 ↔ r = 1/2) := by
  have e : 1/8 - weightedGap r = 2*(r-1/2)^2 * (1/4+r*(1-r)) := by
    rw [weighted r lo hi]; ring
  have pos : 0 < 1/4+r*(1-r) := by linarith [mul_nonneg lo (sub_nonneg.mpr hi)]
  constructor
  · linarith [mul_nonneg (sq_nonneg (r-1/2)) pos.le]
  · constructor
    · intro h
      by_contra hn
      linarith [mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hn)) pos]
    · intro h
      rw [weighted r lo hi,h]
      norm_num

/-- A common strict threshold for all errors on the two measured magnitudes. -/
def separates (r ε : ℝ) := ∃ t : ℝ, ∀ e : ℝ, |e| ≤ ε →
  |response r (alternating 1)| + e < t ∧ t < |response r (block 1)| + e

theorem tolerance (r ε : ℝ) (lo : 0 ≤ r) (hi : r ≤ 1) (hε : 0 ≤ ε) :
    separates r ε ↔ ε < r^2*(1-r) := by
  have e := formula r lo hi
  unfold gap at e
  constructor
  · rintro ⟨t,h⟩
    linarith [(h ε (by simp [abs_of_nonneg hε])).1,(h (-ε) (by simp [abs_of_nonneg hε])).2]
  · intro h
    refine ⟨(|response r (block 1)|+|response r (alternating 1)|)/2,fun d hd => ?_⟩
    rw [abs_le] at hd
    constructor <;> linarith

end
end DeepThought.LagContrast
