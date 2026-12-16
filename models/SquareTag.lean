import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A fixed measurement plan on four equal computational branches.
The inner products are real parts of overlaps, equivalently inner
products after restricting a complex Hilbert space to real scalars. -/
namespace DeepThought.SquareTag
open scoped RealInnerProductSpace
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A permutation interchanging two disjoint pairs. The two directions
in each pair contribute the same real overlap to the correlation. -/
def agree (a b c d : E) : ℝ := (1 + (⟪a,b⟫ + ⟪c,d⟫) / 2) / 2

/-- The diagonal row always agrees. Each of the three other basis
permutations occurs twice in the fixed square. -/
def score (a b c d : E) : ℝ :=
  (3 + 2 * (agree a b c d + agree a c b d + agree a d b c)) / 9

theorem geometry (a b c d : E) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hc : ‖c‖ = 1) (hd : ‖d‖ = 1) :
    score a b c d = (20 + ‖a+b+c+d‖^2) / 36 := by
  simp only [score,agree,norm_add_sq_real,inner_add_left,ha,hb,hc,hd]
  ring

theorem recorded_pair (a b c d : E) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hc : ‖c‖ = 1) (hd : ‖d‖ = 1) (orth : ⟪a,b⟫ = 0) :
    score a b c d ≤ (26 + 4 * Real.sqrt 2) / 36 := by
  have hab : ‖a+b‖ = Real.sqrt 2 := by
    rw [← Real.sqrt_sq (norm_nonneg (a+b)),norm_add_sq_real,ha,hb,orth]
    norm_num
  have bound : ‖a+b+c+d‖ ≤ Real.sqrt 2 + 2 := by
    linarith [norm_add_le (a+b) c,norm_add_le (a+b+c) d]
  rw [geometry a b c d ha hb hc hd]
  nlinarith [sq_le_sq' (by linarith [norm_nonneg (a+b+c+d)]) bound,
    Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]

theorem below_local : (26 + 4 * Real.sqrt 2) / 36 < 8 / 9 := by
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]

theorem obstruction (a b c d : E) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hc : ‖c‖ = 1) (hd : ‖d‖ = 1) (advantage : 8/9 < score a b c d) :
    ⟪a,b⟫ ≠ 0 := by
  intro orth
  exact (not_lt.mpr (recorded_pair a b c d ha hb hc hd orth))
    (below_local.trans advantage)

/-- A device coupled to one of the two computational bits. -/
theorem one_bit (a b : E) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    score a a b b = (7 + 2 * ⟪a,b⟫) / 9 := by
  simp only [score,agree,real_inner_self_eq_norm_sq,ha,hb]
  ring

theorem threshold (a b : E) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    8/9 < score a a b b ↔ 1/2 < ⟪a,b⟫ := by
  rw [one_bit a b ha hb]
  constructor <;> intro h <;> linarith

/-- Equality condition for the upper bound with one distinguished pair. -/
theorem bisector (a b c : E) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hc : ‖c‖ = 1) (align : a+b = Real.sqrt 2 • c) :
    score a b c c = (26 + 4 * Real.sqrt 2) / 36 := by
  have pos : 0 ≤ Real.sqrt 2 + 1 + 1 := by linarith [Real.sqrt_nonneg 2]
  have eq : a+b+c+c = (Real.sqrt 2 + 1 + 1) • c := by
    rw [align,add_smul,add_smul,one_smul]
  rw [geometry a b c c ha hb hc hc,eq,norm_smul,Real.norm_eq_abs,abs_of_nonneg pos,hc]
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]

end
end DeepThought.SquareTag
