import RealRead
import CollectiveRead

namespace DeepThought.RealRings
open Complex DeepThought.ClockPrecision DeepThought.MovingBlindSpot
open DeepThought.CollectiveRead DeepThought.SparseEar DeepThought.RealRead
noncomputable section

/-- The sensor projects onto one rotating reference axis before reporting. -/
def meter (d : ℝ) (z : Phases ℕ) (b : ℝ) (k : ℕ) : ℝ :=
  let t := time d (2^k/2)
  (raw d z t * starRingEnd ℂ (phase 4 t)).re / (1-d) + b

theorem projection (d : ℝ) (cap : d < 1) (z : Phases ℕ) (b : ℝ) :
    meter d z b = reading (coeff z) b := by
  funext k
  have u (t : ℝ) : phase 4 t * starRingEnd ℂ (phase 4 t) = 1 := by
    rw [Complex.mul_conj,normSq_eq_norm_sq,phase,norm_exp]
    simp
  unfold meter reading
  dsimp only
  rw [aggregate,mul_comm _ (hear _ _),mul_assoc, mul_assoc, u,mul_one]
  rw [show (1:ℂ)-d = ((1-d:ℝ):ℂ) by push_cast; rfl,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
  rw [mul_div_cancel_right₀ _ (sub_pos.mpr cap).ne']

theorem determine (d : ℝ) (cap : d < 1) (z w : Phases ℕ) (a b : ℝ)
    (h : meter d z a = meter d w b) : z = w ∧ a = b := by
  rw [projection _ cap,projection _ cap] at h
  obtain ⟨e,eq⟩ := doubling _ _ (finiteSignal z) (finiteSignal w) a b h
  refine ⟨?_,eq⟩
  funext j
  exact Subtype.ext (mul_left_cancel₀ (ofReal_ne_zero.mpr (DeepThought.EnergyTail.pos j).ne')
    (congrFun e j))

end
end DeepThought.RealRings
