import PrimeBeat

namespace DeepThought.ReversibleBeat
open Real
noncomputable section

/-- q is the cotangent multiplier, c and s are q times cosine and sine. -/
theorem lifted {φ q : ℝ → ℝ} {t g δ : ℝ}
    (a : HasDerivAt φ (δ-g*sin (φ t)) t)
    (p : HasDerivAt q (g*(q t*cos (φ t))) t) :
    HasDerivAt (fun r => q r*cos (φ r)) (g*q t-δ*(q t*sin (φ t))) t ∧
    HasDerivAt (fun r => q r*sin (φ r)) (δ*(q t*cos (φ t))) t := by
  constructor
  · convert p.mul a.cos using 1
    linear_combination -g*q t * (sin_sq_add_cos_sq (φ t))
  · convert p.mul a.sin using 1
    ring

theorem compensation {j q : ℝ → ℝ} {t r : ℝ}
    (a : HasDerivAt j (-r*j t) t) (b : HasDerivAt q (r*q t) t) :
    HasDerivAt (fun s => j s*q s) 0 t := by
  convert a.mul b using 1
  ring

theorem reversed (δ g x : ℝ) :
    δ-g*sin (π-x) = δ-g*sin x ∧ g*cos (π-x) = -(g*cos x) := by
  simp [sin_sub, cos_sub]

def scale (u v b x y : ℝ) := u^2+v^2+b^2+2*b*(u*x-v*y)
def horizontal (u v b x y : ℝ) := 2*b*u+(u^2-v^2+b^2)*x-2*u*v*y
def vertical (u v b x y : ℝ) := 2*b*v+2*u*v*x+(u^2-v^2-b^2)*y

theorem cone (u v b x y : ℝ) (h : x^2+y^2=1) :
    scale u v b x y ^ 2 =
      horizontal u v b x y ^ 2 + vertical u v b x y ^ 2 := by
  unfold scale horizontal vertical
  linear_combination -(u^2+v^2-b^2)^2 * h

theorem multiplier (u v b x y : ℝ) (h : x^2+y^2=1) :
    scale u v b x y = (b*x+u)^2+(b*y-v)^2 := by
  unfold scale
  linear_combination -b^2 * h

theorem opposite (u v b x y : ℝ) (det : u^2+v^2-b^2=1) :
    (scale u v b x y + scale u v b (-x) (-y))/2 = 1+2*b^2 := by
  unfold scale
  linarith

theorem orderCost (b : ℝ) :
    let r := b^2/(1+b^2)
    r < 1 ∧ (1+r)/(1-r) = 1+2*b^2 ∧ 1/(1-r) = 1+b^2 := by
  dsimp
  have p : 0 < 1+b^2 := by positivity
  have e : 1-b^2/(1+b^2) = 1/(1+b^2) := by field_simp; ring
  rw [e]
  refine ⟨(div_lt_one p).mpr (by linarith), ?_, ?_⟩
  · field_simp
    ring
  · simp

/-- A finite budget on the mean hidden multiplier limits squared coherence. -/
theorem ceiling (b M : ℝ) (cap : 1+2*b^2 ≤ M) :
    b^2/(1+b^2) ≤ (M-1)/(M+1) := by
  have p : 0 < M+1 := by nlinarith [sq_nonneg b]
  rw [div_le_div_iff₀ (by positivity) p]
  linarith

end
end DeepThought.ReversibleBeat
