import SquareCeiling

/-! Scalar certificates for general qubit effects on a Bell pair.
The reduction from the Born probabilities is given in QUBIT.md. -/
namespace DeepThought.SquareBudget
noncomputable section

def loss (a b : ℝ) := a+b-2*a*b

theorem mismatch (a b : ℝ) (ha : a ≤ 1/2) (hb : 1/2 ≤ b) :
    1/2 ≤ loss a b := by
  unfold loss
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]

theorem paired (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (la : a ≤ 1/2) (lb : b ≤ 1/2) :
    2*a*b ≤ loss a b ∧ (a+b)/2 ≤ loss a b := by
  unfold loss
  constructor <;> nlinarith [mul_nonneg ha (sub_nonneg.mpr lb),
    mul_nonneg hb (sub_nonneg.mpr la)]

theorem no_small_line (x y z : ℝ) (sq : x^2+y^2+z^2 ≤ 281/200) :
    x+y+z < 219/100 := by
  nlinarith [sq_nonneg (x-y),sq_nonneg (y-z),sq_nonneg (x-z)]

theorem one_small_entry (x y z : ℝ) (low : x ≤ 1/2)
    (sq : y^2+z^2 ≤ 281/200) : x+y+z < 219/100 := by
  have h : y+z < 169/100 := by nlinarith [sq_nonneg (y-z)]
  linarith

/-- D is the total deficit of the dominant biases, P the sum of
their products on matched fixed cells, T the scalar leakage on the
other cells. F and V count correlation losses on the two regions. -/
theorem charge (D P T F V : ℝ) (d : 0 ≤ D)
    (fixed : D - 2*P ≤ F) (half : D/2 ≤ F)
    (products : P+T ≤ D^2/4) (leak : 2*T ≤ V) (high : F+V ≤ 81/100) :
    41/100*D ≤ F-T := by
  by_cases h : D ≤ 6/5
  · nlinarith [mul_nonneg d (sub_nonneg.mpr h)]
  · linarith

theorem normalization :
    (9 + (3 + 3*Real.sqrt 3))/18 = SquareCycle.score (Real.sqrt 3/2) := by
  unfold SquareCycle.score
  ring

theorem ceiling (D P T F V C : ℝ) (d : 0 ≤ D)
    (fixed : D - 2*P ≤ F) (half : D/2 ≤ F)
    (products : P+T ≤ D^2/4) (leak : 2*T ≤ V)
    (rounded : C ≤ 3 + 3*Real.sqrt 3 + 81/200*D + T - F)
    (total : C = 9 - F - V) :
    C ≤ 3 + 3*Real.sqrt 3 := by
  have lo : 819/100 < 3 + 3*Real.sqrt 3 := by
    nlinarith [Real.sqrt_nonneg 3,Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  by_cases h : F+V ≤ 81/100
  · linarith [charge D P T F V d fixed half products leak h]
  · linarith

end
end DeepThought.SquareBudget
