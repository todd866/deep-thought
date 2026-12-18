import Mathlib

namespace DeepThought.QuarterCircle
noncomputable section

abbrev M := Matrix (Fin 3) (Fin 3) ℝ
def Rows (A : M) := ∀ i, A i 0 + A i 1 + A i 2 = 1
def circ (x y z : ℝ) : M := !![x,y,z; z,x,y; y,z,x]
def avg (A : M) : M := circ
  ((A 0 0 + A 1 1 + A 2 2)/3)
  ((A 0 1 + A 1 2 + A 2 0)/3)
  ((A 0 2 + A 1 0 + A 2 1)/3)
def defect (A : M) : ℝ :=
  ((A 0 0 + A 1 2 + A 2 1 - 1)^2 +
   (A 0 1 + A 1 0 + A 2 2 - 1)^2 +
   (A 0 2 + A 1 1 + A 2 0 - 1)^2)/6

theorem decomposition (A : M) (h : Rows A) :
    (avg A).det = A.det + defect A := by
  have e (i) : A i 2 = 1 - A i 0 - A i 1 := by linarith [h i]
  simp [Matrix.det_fin_three, avg, circ, defect, e]
  ring

theorem blend (A : M) (h : Rows A) (t : ℝ) :
    ((1-t) • A + t • avg A).det = A.det + (t*(2-t))*defect A := by
  have e (i) : A i 2 = 1 - A i 0 - A i 1 := by linarith [h i]
  simp [Matrix.det_fin_three, avg, circ, defect, e]
  ring

theorem monotoneDet (A : M) (h : Rows A) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    A.det ≤ ((1-t) • A + t • avg A).det := by
  rw [blend A h]
  have h₀ := ht.1
  have h₂ : 0 ≤ 2-t := by linarith [ht.2]
  unfold defect
  exact le_add_of_nonneg_right (by positivity)

theorem radial (x y z r : ℝ) (h : x+y+z = 1) :
    (circ ((1-r)/3+r*x) ((1-r)/3+r*y) ((1-r)/3+r*z)).det =
      r^2 * (circ x y z).det := by
  have e : z = 1-x-y := by linarith
  simp [Matrix.det_fin_three, circ, e]
  ring

theorem edge (x : ℝ) :
    (circ x (1-x) 0).det = 1/4 + 3*(x-1/2)^2 := by
  simp [Matrix.det_fin_three, circ]
  ring

theorem radialEndpoint (x y z : ℝ) (h : x+y+z = 1)
    (nn : 0 ≤ min x (min y z)) (pos : 0 < (circ x y z).det) :
    let m := min x (min y z)
    0 < 1-3*m ∧ 1 ≤ 1/(1-3*m) := by
  dsimp
  have hx := min_le_left x (min y z)
  have hy := (min_le_right x (min y z)).trans (min_le_left y z)
  have hz := (min_le_right x (min y z)).trans (min_le_right y z)
  have d : 0 < 1-3*min x (min y z) := by
    by_contra! bad
    have a : x = 1/3 := by linarith
    have b : y = 1/3 := by linarith
    have c : z = 1/3 := by linarith
    norm_num [Matrix.det_fin_three, circ, a,b,c] at pos
  exact ⟨d, (le_div_iff₀ d).mpr (by linarith)⟩

end
end DeepThought.QuarterCircle
