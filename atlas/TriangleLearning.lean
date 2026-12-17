import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace DeepThought.TriangleLearning

def edge (a b offset : Bool) := a ^^ b ^^ offset

theorem cancel (a b c x y z : Bool) :
    (edge a b x ^^ edge b c y ^^ edge c a z) = (x ^^ y ^^ z) := by
  cases a <;> cases b <;> cases c <;> cases x <;> cases y <;> cases z <;> decide

theorem vote (a b c x y z : Bool) :
    ((x ^^ y ^^ z) ^^ edge b c y ^^ edge c a z) = edge a b x := by
  cases a <;> cases b <;> cases c <;> cases x <;> cases y <;> cases z <;> decide

/-- A ring of triangles with inner edges a,b,c,d and private outer edges.
Flipping one inner edge and its companion preserves local checks. -/
theorem hole (a b c d e f : Bool) :
    ((!a ^^ !e ^^ f) = (a ^^ e ^^ f)) ∧
    ((!a ^^ b ^^ c ^^ d) ≠ (a ^^ b ^^ c ^^ d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

theorem bias (p : ℚ) :
    (1-p)^3 + 3*p^2*(1-p) - (3*p*(1-p)^2+p^3) = (1-2*p)^3 := by ring

theorem threshold (t sample mean : ℚ) (ht : 0 < t)
    (accurate : |sample-mean| < t)
    (casesMean : mean = 0 ∨ 2*t ≤ |mean|) :
    (t < |sample| ↔ mean ≠ 0) ∧ (mean ≠ 0 → (0 < sample ↔ 0 < mean)) := by
  obtain ⟨hl, hu⟩ := abs_lt.mp accurate
  rcases casesMean with hz | hm
  · subst mean
    simp only [sub_zero] at accurate
    simp [not_lt_of_ge accurate.le]
  · rcases le_abs.mp hm with h | h
    · have a : t < sample := by linarith
      simp [a.trans_le (le_abs_self sample), show mean ≠ 0 by linarith,
        show 0 < sample by linarith, show 0 < mean by linarith]
    · have a : t < -sample := by linarith
      simp [a.trans_le (neg_le_abs sample), show mean ≠ 0 by linarith,
        show ¬ 0 < sample by linarith, show ¬ 0 < mean by linarith]

end DeepThought.TriangleLearning
