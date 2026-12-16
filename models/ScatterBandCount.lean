import ScatterUnwind

/-! At one common tolerance, at most two of the middle-pair projections
can each support a full phase. Adjacent bands can overlap. -/
namespace DeepThought.ScatterBandCount
open ScatterCube ScatterBand ScatterTriple
open ScatterTolerance (barrier)
noncomputable section

theorem apart (p : Cube) {k j : ℕ} (h : k + 2 ≤ j) : high p j < low p k := by
  have a := ScatterTolerance.floor p (k+2)
  have b := ScatterTolerance.cap p (k+4)
  have c := (ScatterTolerance.cap p (j+2)).trans
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (show k+4 ≤ j+2 by omega))
  rw [show k+4 = (k+2)+2 by omega, pow_add] at b c
  unfold high low
  have hp : 0 < (1/4 : ℝ)^(k+2) := by positivity
  linarith

theorem adjacent {p : Cube} {δ : ℝ} {k j : ℕ}
    (hk : FullPhase p k δ) (hj : FullPhase p j δ) : j ≤ k+1 := by
  by_contra! h
  have a := ((sharp p k δ).mp hk).1
  have b := ((sharp p j δ).mp hj).2
  exact (apart p (k := k) (j := j) (by omega)).not_ge (a.trans b.le)

def setting : Cube := fun i => if i ≤ 2 then 0 else 1

theorem overlap : FullPhase setting 0 (9/640) ∧ FullPhase setting 1 (9/640) := by
  rw [sharp, sharp]
  have a := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have b : 17/10 < Real.sqrt 3 := by nlinarith [Real.sqrt_nonneg 3]
  have d := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 4)
  norm_num [low, high, setting, barrier, ScatterTolerance.μ, ScatterSplit.means,
    ScatterGate.avg, tape, ScatterArc.arc]
  constructor <;> constructor <;> nlinarith

theorem zero_unique {δ : ℝ} {k j : ℕ}
    (hk : FullPhase 0 k δ) (hj : FullPhase 0 j δ) : k = j := by
  wlog le : k ≤ j generalizing k j
  · exact (this hj hk (le_of_not_ge le)).symm
  have a := adjacent hk hj
  by_contra h
  have e : j = k+1 := by omega
  subst j
  have x := ((sharp 0 k δ).mp hk).1
  have y := ((sharp 0 (k+1) δ).mp hj).2
  rw [(ScatterUnwind.zero_dial k).1, (ScatterUnwind.zero_dial k).2] at x
  rw [(ScatterUnwind.zero_dial (k+1)).2, show k+1+2 = k+2+1 by omega, pow_succ] at y
  linarith [show 0 < (1/4 : ℝ)^(k+2) by positivity]

end
end DeepThought.ScatterBandCount
