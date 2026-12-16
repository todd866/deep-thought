import Mathlib.Algebra.Group.Basic

/-! Eliminate the unknown constant offset using differences of residuals.
r and s are the sum-rule residuals at ticks six and seven.
u,v,w are the tripled readings at ticks four, five and six. -/
namespace DeepThought.PhaseReset
variable {X : Type*} [AddCommGroup X]

def fitsA (r s : X) := r = s
def fitsB (r s u v : X) := r + u = 0 ∧ s + v = 0
def fitsC (r s v w : X) := r + v = 0 ∧ s + w = 0

theorem identify (r s u v w : X)
    (probeB : fitsB r s u v → v ≠ u)
    (probeC : fitsC r s v w → w ≠ v) :
    (fitsA r s → ¬ fitsB r s u v) ∧
    (fitsA r s → ¬ fitsC r s v w) ∧
    (fitsB r s u v → ¬ fitsC r s v w) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ha hb
    apply probeB hb
    apply add_left_cancel (a := s)
    rw [hb.2, ← show r = s from ha, hb.1]
  · intro ha hc
    apply probeC hc
    apply add_left_cancel (a := s)
    rw [hc.2, ← show r = s from ha, hc.1]
  · intro hb hc
    apply probeC hc
    apply add_left_cancel (a := s)
    rw [hc.2, hb.2]

theorem choose_pulse (p q z : X) (distinct : p ≠ q) :
    z + p ≠ 0 ∨ z + q ≠ 0 := by
  by_cases h : z + p = 0
  · exact Or.inr (fun hz => distinct (add_left_cancel (h.trans hz.symm)))
  · exact Or.inl h

end DeepThought.PhaseReset
