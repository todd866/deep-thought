import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace DeepThought.Stiffness

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def cost (q a u : K) := (u-q)^2 + a*u^2

/-- Each mode has excess exactly equal to a weighted squared discrepancy. -/
theorem excess (q a u v : K) (balance : (1+a)*v = q) :
    cost q a u - cost q a v = (1+a)*(u-v)^2 := by
  unfold cost
  linear_combination 2*(u-v)*balance

theorem minimum (q a u v : K) (ha : 0 ≤ a) (balance : (1+a)*v = q) :
    cost q a u ≤ cost q a v ↔ u = v := by
  constructor
  · intro h
    by_contra bad
    have pos := mul_pos (show 0 < 1+a by linarith) (sq_pos_of_ne_zero (sub_ne_zero.mpr bad))
    linarith [excess q a u v balance]
  · rintro rfl
    exact le_rfl

/-- H = integral |u|²/r, G = squared gradient norm of sqrt(r) u,
D = integral r |grad u|². L is the L³ norm, C the Sobolev constant. -/
theorem endpoint (H G D L C : K) (identity : 4*G + 3*H = 4*D)
    (interp : L^4 ≤ H * (C^2 * G)) : 3*L^4 ≤ C^2*D^2 := by
  have cert : 4*(C^2*D^2 - 3*(H*(C^2*G))) = (C*(2*D-3*H))^2 := by
    linear_combination -3*H*C^2*identity
  linarith [sq_nonneg (C*(2*D-3*H))]

/-- For a rescaled test bump of amplitude M/r and radius r, A and B
are its original squared mass and gradient norms. w bounds stiffness. -/
theorem cheap (r w A B M ε : K) (hr : 0 < r) (hb : 0 ≤ B)
    (hw : w ≤ r^2) (small : M^2*r*(A+B) ≤ ε) :
    (M/r)^2*r^3*A + (M/r)^2*r*w*B ≤ ε := by
  have h := mul_le_mul_of_nonneg_left hw (show 0 ≤ (M/r)^2*r*B by positivity)
  have eq : (M/r)^2*r^3*A + (M/r)^2*r*r^2*B = M^2*r*(A+B) := by
    field_simp
  linarith

end DeepThought.Stiffness

namespace DeepThought.Stiffness
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- N=m¹² independent input channels of amplitude m⁻⁶, visible gain m⁻¹. -/
theorem residual (m : K) (hm : m ≠ 0) :
    m^12 * (1/m^6)^2 = 1 ∧
    m^12 * (1/m * (1/m^6))^2 = 1/m^2 ∧
    m^12 * (1/m * (1/m^6)) = m^5 := by
  constructor
  · field_simp
  constructor <;> field_simp

/-- Hidden share and visible peak can both exceed arbitrary prescribed
thresholds by taking m large. Here δ bounds the visible energy. -/
theorem escape (m δ peak : K) (hm : 0 < m) (hd : 1 < δ*m^2) (hp : peak < m^5) :
    1-δ < 1-m^12*(1/m*(1/m^6))^2 ∧ peak < m^12*(1/m*(1/m^6)) := by
  obtain ⟨_,e,p⟩ := residual m hm.ne'
  rw [e,p]
  exact ⟨sub_lt_sub_left ((div_lt_iff₀ (by positivity : 0 < m^2)).mpr hd) 1,hp⟩

end DeepThought.Stiffness
