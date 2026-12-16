import LockPulse

/-! A scheduled phase turn inherits the compact ramp's bounded residual.
The feedback term can be treated as an adversarial contribution, while
the turn itself is confined to its assigned open time slot. -/
namespace DeepThought.LockTurn
open Real LockBudget LockPulse
noncomputable section

theorem motion {g ε L : ℝ} (hg : 0 ≤ g) (hL : 0 < L)
    (room : 2*Real.pi / L + g ≤ ε) (j : ℕ) (b c : Bool) (t : ℝ) :
    ∃ v, HasDerivAt (turn L j b c) v t ∧
      |v + g * sin (2 * turn L j b c t)| ≤ ε ∧
      (v + g * sin (2 * turn L j b c t) ≠ 0 →
        (j:ℝ) < t/L ∧ t/L < (j:ℝ)+1) := by
  let s : ℝ := t / L - j
  obtain ⟨q, hq, hqbound, hqoutside⟩ := velocity s
  have hs : HasDerivAt (fun x : ℝ => x / L - (j : ℝ)) (1 / L) t := by
    simpa using ((hasDerivAt_id' t).div_const L |>.sub_const (j : ℝ))
  have hturn : HasDerivAt (turn L j b c) ((centre c - centre b) * q / L) t := by
    have hcomp := hq.comp t hs
    have hmul := hcomp.const_mul (centre c - centre b)
    have hadd := hmul.add_const (centre b)
    unfold turn
    convert hadd using 1
    · funext x
      simp only [Function.comp_apply]
      ring
    · ring
  have hcentre : |centre c - centre b| ≤ Real.pi := by
    cases b <;> cases c <;> simp [centre, abs_of_nonneg pi_pos.le, pi_pos.le]
  have hv : |((centre c - centre b) * q / L)| ≤ 2 * Real.pi / L := by
    have hprod : |centre c - centre b| * |q| ≤ 2 * Real.pi := by
      calc
        |centre c - centre b| * |q| ≤ Real.pi * |q| :=
          mul_le_mul_of_nonneg_right hcentre (abs_nonneg q)
        _ ≤ Real.pi * 2 :=
          mul_le_mul_of_nonneg_left hqbound (by positivity)
        _ = 2 * Real.pi := by ring
    rw [abs_div, abs_of_pos hL, abs_mul]
    exact div_le_div_of_nonneg_right hprod hL.le
  refine ⟨_, hturn, ?_, ?_⟩
  · calc
      |((centre c - centre b) * q / L) + g * sin (2 * turn L j b c t)|
          ≤ |((centre c - centre b) * q / L)| + |g * sin (2 * turn L j b c t)| :=
            abs_add_le _ _
      _ ≤ 2 * Real.pi / L + g := by
        gcongr
        rw [abs_mul, abs_of_nonneg hg]
        exact mul_le_of_le_one_right hg (abs_sin_le_one _)
      _ ≤ ε := room
  · intro hn
    by_contra hout
    have hsout : s ≤ 0 ∨ 1 ≤ s := by
      by_contra h
      apply hout
      constructor
      · apply lt_of_not_ge
        intro h'
        apply h
        left
        dsimp [s]
        linarith
      · apply lt_of_not_ge
        intro h'
        apply h
        right
        dsimp [s]
        linarith
    obtain rfl := hqoutside hsout
    apply hn
    unfold turn
    rcases hsout with hsout | hsout
    · rw [left hsout]
      cases b <;> simp [centre]
    · rw [right hsout]
      cases c <;> simp [centre]

theorem constant {g ε L : ℝ} (he : 0 ≤ ε) (j : ℕ) (b : Bool) (t : ℝ) :
    ∃ v, HasDerivAt (turn L j b b) v t ∧
      |v + g * sin (2 * turn L j b b t)| ≤ ε ∧
      v + g * sin (2 * turn L j b b t) = 0 := by
  refine ⟨0, ?_, ?_, ?_⟩
  · have hturn : turn L j b b = fun _ => centre b := by
      funext x
      simp [turn]
    rw [hturn]
    exact hasDerivAt_const t (centre b)
  · have hturn : turn L j b b t = centre b := by simp [turn]
    rw [hturn]
    cases b <;> simp [centre, he]
  · have hturn : turn L j b b t = centre b := by simp [turn]
    rw [hturn]
    cases b <;> simp [centre]

end
end DeepThought.LockTurn
