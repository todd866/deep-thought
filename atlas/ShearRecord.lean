import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.Linarith

namespace DeepThought.ShearRecord

noncomputable def pulse (s : ℝ) := expNegInvGlue s * expNegInvGlue (1-s)
noncomputable def readout (a t y : ℝ) := a * pulse (t-y)

theorem smooth (n : ℕ) : ContDiff ℝ n pulse := by
  exact expNegInvGlue.contDiff.mul
    (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id))

theorem reversible (f : ℝ → ℝ) (t y : ℝ) : f ((y+t)-t) = f y := by simp

/-- Transport is the sole nonconstant component of this Euler ansatz. -/
theorem transport (a t y : ℝ) :
    deriv (fun s => readout a s y) t + deriv (readout a t) y = 0 := by
  have d := ((smooth 1).differentiable (by norm_num) (t-y)).hasDerivAt
  have ht := (d.comp t ((hasDerivAt_id' t).sub_const y)).const_mul a
  have hy := (d.comp y ((hasDerivAt_id' y).const_sub t)).const_mul a
  change HasDerivAt (fun s => readout a s y) _ t at ht
  change HasDerivAt (readout a t) _ y at hy
  rw [ht.deriv,hy.deriv]
  ring

theorem past (a t y : ℝ) (ht : t ≤ 0) (hy : 0 ≤ y) : readout a t y = 0 := by
  simp [readout,pulse, expNegInvGlue.zero_of_nonpos (show t-y ≤ 0 by linarith)]

theorem energy (a t y : ℝ) : readout a t y ^ 2 = readout (-a) t y ^ 2 := by
  simp [readout]

theorem split (t : ℝ) (lo : 0 < t) (hi : t < 1) :
    readout (-1) t 0 < 0 ∧ 0 < readout 1 t 0 := by
  have h := mul_pos (expNegInvGlue.pos_of_pos lo)
    (expNegInvGlue.pos_of_pos (show 0 < 1-t by linarith))
  simpa [readout,pulse] using h

end DeepThought.ShearRecord

namespace DeepThought.ShearRecord

abbrev History := {s : ℝ // s ≤ 0} → {y : ℝ // 0 ≤ y} → ℝ
noncomputable def record (a : ℝ) : History := fun s y => readout a s.val y.val

/-- Even an arbitrary function of the full downstream past and the global
squared transverse speed at the cut cannot predict every continuation. -/
theorem noPredictor (t : ℝ) (lo : 0 < t) (hi : t < 1) :
    ¬ ∃ P : History → (ℝ → ℝ) → ℝ,
      ∀ a : ℝ, P (record a) (fun y => readout a 0 y ^ 2) = readout a t 0 := by
  rintro ⟨P,h⟩
  have same : record 1 = record (-1) := by
    funext s y
    exact (past 1 _ _ s.property y.property).trans (past (-1) _ _ s.property y.property).symm
  have e := h 1
  rw [same, funext (energy 1 0), h (-1)] at e
  obtain ⟨l,r⟩ := split t lo hi
  linarith

theorem upstream (a t : ℝ) : readout a t 0 = readout a 0 (-t) := by
  simp [readout]

end DeepThought.ShearRecord
