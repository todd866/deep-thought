import ReversibleBeat

namespace DeepThought.BoundedBeat
open Real
noncomputable section

def speed (δ g x : ℝ) := δ-g*sin x

theorem speedBounds {g : ℝ} (p : 0 ≤ g) (δ x : ℝ) :
    δ-g ≤ speed δ g x ∧ speed δ g x ≤ δ+g := by
  unfold speed
  constructor <;> linarith [mul_le_mul_of_nonneg_left (sin_le_one x) p,
    mul_le_mul_of_nonneg_left (neg_one_le_sin x) p]

theorem invariant {φ q : ℝ → ℝ} {t g δ : ℝ}
    (a : HasDerivAt φ (speed δ g (φ t)) t)
    (p : HasDerivAt q (g*cos (φ t)*q t) t) :
    HasDerivAt (fun s => q s * speed δ g (φ s)) 0 t := by
  unfold speed at *
  convert p.mul ((a.sin.const_mul g).const_sub δ) using 1
  ring

theorem amplification {δ g : ℝ} (p : 0 ≤ g) (h : g < δ) (x y : ℝ) :
    0 < speed δ g x / speed δ g y ∧
    speed δ g x / speed δ g y ≤ (δ+g)/(δ-g) := by
  obtain ⟨l,u⟩ := speedBounds p δ x
  have b := (speedBounds p δ y).1
  have py : 0 < speed δ g y := by linarith
  refine ⟨div_pos (by linarith) py, ?_⟩
  rw [div_le_div_iff₀ py (sub_pos.mpr h)]
  exact (mul_le_mul_of_nonneg_right u (sub_pos.mpr h).le).trans
    (mul_le_mul_of_nonneg_left b (by linarith))

theorem capacity {s M R : ℝ} (p : 0 < s) (m : 0 ≤ M) (h : R < 1) :
    s*((1+R)/(1-R)) ≤ M ↔ R ≤ (M-s)/(M+s) := by
  rw [← mul_div_assoc, div_le_iff₀ (sub_pos.mpr h), le_div_iff₀ (by positivity)]
  constructor <;> intro a <;> linarith

theorem attained (δ g : ℝ) :
    speed δ g (-(π/2)) / speed δ g (π/2) = (δ+g)/(δ-g) := by
  simp [speed]

theorem tube {s w q r M : ℝ} (ps : 0 ≤ s) (pw : 0 ≤ w)
    (pq : 0 ≤ q) (pr : 1 ≤ r) (h : q ≤ r) (init : r^2*(s+w) ≤ M^2) :
    s + q^2*w ≤ M^2 := by
  have b : q^2 ≤ r^2 := pow_le_pow_left₀ pq h 2
  have a : 1 ≤ r^2 := by nlinarith
  linarith [mul_le_mul_of_nonneg_right a ps, mul_le_mul_of_nonneg_right b pw]

theorem quadratic {r V z : ℝ} (h : -V*r ≤ z) :
    0 ≤ z + r^2/2 + V^2/2 := by nlinarith [sq_nonneg (r-V)]

def guardEnergy (V M r z : ℝ) := z + V*(max (r-M) 0)^3 + V*(M+1)

theorem flat {V M r z : ℝ} (h : r ≤ M) :
    guardEnergy V M r z = z + V*(M+1) := by
  simp [guardEnergy, max_eq_right (sub_nonpos.mpr h)]

theorem nonnegative {V M r z : ℝ} (p : 0 < V) (h : -V*r ≤ z) :
    0 ≤ guardEnergy V M r z := by
  unfold guardEnergy
  by_cases a : r-M ≤ 1
  · linarith [mul_le_mul_of_nonneg_left a p.le,
      mul_nonneg p.le (pow_nonneg (le_max_right (r-M) 0) 3)]
  · have b : 1 ≤ r-M := by linarith
    have c : r-M ≤ (r-M)^3 := by
      nlinarith [mul_nonneg (show 0 ≤ (r-M)^2-1 by nlinarith) (show 0 ≤ r-M by linarith)]
    rw [max_eq_left (by linarith : 0 ≤ r-M)]
    linarith [mul_le_mul_of_nonneg_left c p.le]

end
end DeepThought.BoundedBeat
