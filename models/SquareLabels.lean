import SquareRecover

/-! Scalar certificates for the conditional classical label argument. -/
namespace DeepThought.SquareLabels
noncomputable section

theorem atom (w p : ℝ) (h : 0 ≤ p) (cap : w*p ≤ 1/4) :
    4*w*p^2 ≤ p := by
  nlinarith [mul_le_mul_of_nonneg_right cap h]

theorem energy (w a b c d : ℝ) (total : a+b+c+d = 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (pa : w*a ≤ 1/4) (pb : w*b ≤ 1/4) (pc : w*c ≤ 1/4) (pd : w*d ≤ 1/4) :
    w*((a+b-c-d)^2+(a-b+c-d)^2+(a-b-c+d)^2) ≤ 1-w := by
  have eq : w*(a+b+c+d)^2 = w := by rw [total]; ring
  calc
    _ = 4*w*a^2 + 4*w*b^2 + 4*w*c^2 + 4*w*d^2 - w*(a+b+c+d)^2 := by ring
    _ ≤ 1-w := by
      rw [eq]
      linarith only [total,atom w a ha pa,atom w b hb pb,atom w c hc pc,atom w d hd pd]

theorem even_row (w q : ℝ) (cap : w*q ≤ 1/4) :
    w*(3*q - (1-q)) ≤ 1-w := by linarith

def cap (w : ℝ) := max (2-w) (3*w)

theorem parity (w x y z : ℝ)
    (h : (x ≤ w ∧ y ≤ 1-w ∧ z ≤ 1-w) ∨ (x ≤ w ∧ y ≤ w ∧ z ≤ w)) :
    x+y+z ≤ cap w := by
  rcases h with ⟨a,b,c⟩ | ⟨a,b,c⟩
  · exact (show x+y+z ≤ 2-w by linarith).trans (le_max_left _ _)
  · exact (show x+y+z ≤ 3*w by linarith).trans (le_max_right _ _)

theorem light (w : ℝ) (h : w ≤ 1/2) : cap w = 2-w :=
  max_eq_left (by linarith)

theorem heavy (w s : ℝ) (h : 1/2 ≤ w) (bound : s ≤ cap w + 7*(1-w)) :
    s ≤ 5 := by
  rw [cap,max_eq_right (show 2-w ≤ 3*w by linarith)] at bound
  linarith

theorem three (a b c x y z : ℝ) (mass : a+b+c = 1)
    (ax : x ≤ cap a) (byy : y ≤ cap b) (cz : z ≤ cap c)
    (cx : x ≤ 7*a) (cy : y ≤ 7*b) (cc : z ≤ 7*c) :
    (9+x+y+z)/18 ≤ 7/9 := by
  suffices x+y+z ≤ 5 by linarith
  rcases le_total a (1/2) with ha|ha
  · rcases le_total b (1/2) with hb|hb
    · rcases le_total c (1/2) with hc|hc
      · rw [light a ha] at ax
        rw [light b hb] at byy
        rw [light c hc] at cz
        linarith
      · exact heavy c _ hc (by linarith)
    · exact heavy b _ hb (by linarith)
  · exact heavy a _ ha (by linarith)

theorem stability (w s : ℝ) (h : 5 < s) (bound : s ≤ cap w + 7*(1-w)) :
    w ≤ 9*(1-(9+s)/18)/4 := by
  rcases le_total w (1/2) with hw|hw
  · rw [light w hw] at bound
    linarith
  · exact False.elim ((not_le.mpr h) (heavy w s hw bound))

theorem noisy (t p : ℝ) (ht : 0 ≤ t) (hp : p ≤ 2/3) :
    (1-t)/2+t*p ≤ 1/2+t/6 := by
  nlinarith [mul_le_mul_of_nonneg_left hp ht]

theorem threshold (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 1) :
    8/9 < (3+t+Real.sqrt (1+t+t^2))/6 ↔ (1-t)/2 < 11/102 := by
  have sq := Real.sq_sqrt (show 0 ≤ 1+t+t^2 by linarith [sq_nonneg t])
  have pos := Real.sqrt_nonneg (1+t+t^2)
  constructor
  · intro h
    have e : 7/3-t < Real.sqrt (1+t+t^2) := by linarith
    nlinarith [mul_pos (sub_pos.mpr e) (show 0 < Real.sqrt (1+t+t^2)+(7/3-t) by linarith)]
  · intro h
    by_contra! he
    have e : Real.sqrt (1+t+t^2) ≤ 7/3-t := by linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr e)
      (show 0 ≤ Real.sqrt (1+t+t^2)+(7/3-t) by linarith)]

end
end DeepThought.SquareLabels
