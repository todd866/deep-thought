import ObserverHolonomy

noncomputable section
namespace DeepThought.ObserverTube
open ObserverHopf

theorem chord (p : Pair) (unit : power p = 1) :
    (H p).1^2+(H p).2.1^2+((H p).2.2-1)^2 = 4*(p.c^2+p.d^2) := by
  have h := sphere p
  rw [unit] at h
  unfold power at unit
  simp only [H] at h ⊢
  linear_combination h - 2*unit

-- a = cos r, b = sin r, u and v are the two angular velocities.
theorem polar (a b u v : ℝ) (unit : a^2+b^2 = 1) (hor : a^2*u+b^2*v = 0) :
    a*u = b*(a*b*(u-v)) ∧ a^2*u^2+b^2*v^2 = (a*b*(u-v))^2 := by
  constructor
  · linear_combination a*hor - a*u*unit
  · linear_combination (a^2*u+b^2*v)*hor - (a^2*u^2+b^2*v^2)*unit

-- T = tan R, t = tan r, w = sqrt(T²-t²), k = angular speed component.
theorem charge (T t w k dr speed : ℝ) (ht : 0 ≤ T) (hs : 0 ≤ speed)
    (weights : t^2+w^2 = T^2) (velocity : dr^2+k^2 = speed^2) :
    t*|k| + w*|dr| ≤ T*speed := by
  have e : (t*|k| + w*|dr|)^2 + (w*|k| - t*|dr|)^2 = (T*speed)^2 := by
    calc
      _ = (t^2+w^2)*(|dr|^2+|k|^2) := by ring
      _ = _ := by rw [sq_abs,sq_abs,weights,velocity,mul_pow]
  nlinarith [sq_nonneg (w*|k| - t*|dr|),mul_nonneg ht hs]

-- x = length budget / π, s = sin R and c = cos R.
theorem unrestricted (x s c y phase : ℝ) (unit : s^2+c^2 = 1)
    (circle : x^2+y^2 = 1) (hc : 0 < c)
    (bound : phase*c ≤ x*s+c-1) : phase ≤ 1-y := by
  apply le_of_mul_le_mul_right _ hc
  nlinarith [sq_nonneg (x-s),sq_nonneg (y-c)]

theorem clipped (x s c b a phase : ℝ) (unit : s^2+c^2 = 1)
    (cap : b^2+a^2 = 1) (hc : 0 < c) (ha : 0 < a)
    (order : 0 ≤ s ∧ s ≤ b ∧ b ≤ x)
    (bound : phase*c ≤ x*s+c-1) : phase*a ≤ x*b+a-1 := by
  have ac : a ≤ c := by nlinarith [order.1,order.2.1]
  have pos : 0 ≤ b*c-s*a := by nlinarith [order.1,order.2.1]
  have dot : b*s+a*c ≤ 1 := by nlinarith [sq_nonneg (b-s),sq_nonneg (a-c)]
  have base : c-a ≤ b*(b*c-s*a) := by
    nlinarith [mul_le_mul_of_nonneg_left dot ha.le, congrArg (fun z : ℝ => z*c) cap]
  apply le_of_mul_le_mul_right _ hc
  nlinarith [mul_le_mul_of_nonneg_right order.2.2 pos, mul_le_mul_of_nonneg_right bound ha.le]

theorem antipode (x b a : ℝ) (ha : 0 < a) :
    1 ≤ (x*b+a-1)/a ↔ 1 ≤ x*b := by
  rw [le_div_iff₀ ha]
  constructor <;> intro h <;> linarith

end DeepThought.ObserverTube
