import ScatterRepeat

/-! The outgoing loads are independent closed intervals once the exact
paired snapshot and visible history have been specified. Every choice of
loads, including every endpoint, has a lift to a complete initial state. -/
namespace DeepThought.ScatterLoads
open ScatterGate ScatterLine ScatterCube ScatterPairs ScatterTorus ScatterRepeat
open ScatterTolerance (μ barrier)
noncomputable section

theorem cost (p : Cube) (z : Torus) (n : ℕ) :
    outgoing (realise p z) n = barrier p n * (z n : ℂ).im^2 := by
  simp [outgoing, realise, ScatterSplit.put, ScatterSplit.write, seed, err, avg, spin,
    ScatterGate.sq, barrier]
  ring

theorem unit (z : Circle) : (z : ℂ).re^2 + (z : ℂ).im^2 = 1 := by
  rw [pow_two, pow_two, ← Complex.normSq_apply, Circle.normSq_coe]

theorem bounds {s : State Bool} {p : Cube} (h : s ∈ paired p) (n : ℕ) :
    outgoing s n ∈ Set.Icc 0 (barrier p n) := by
  refine ⟨nonneg s n, ?_⟩
  rw [← full] at h
  obtain ⟨z, rfl⟩ := h
  rw [cost]
  have le : (z n : ℂ).im^2 ≤ 1 := by linarith [unit (z n), sq_nonneg (z n : ℂ).re]
  exact mul_le_of_le_one_right (by unfold barrier; positivity) le

theorem phase {a b : ℝ} (hb : 0 < b) (ha : a ∈ Set.Icc 0 b) :
    ∃ z : Circle, b * (z : ℂ).im^2 = a := by
  have lo : 0 ≤ a/b := div_nonneg ha.1 hb.le
  have hi : 0 ≤ 1-a/b := sub_nonneg.mpr ((div_le_one hb).mpr ha.2)
  let w : ℂ := ⟨Real.sqrt (1-a/b), Real.sqrt (a/b)⟩
  have hw : ‖w‖^2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    change Real.sqrt _ * Real.sqrt _ + Real.sqrt _ * Real.sqrt _ = _
    rw [Real.mul_self_sqrt hi, Real.mul_self_sqrt lo, sub_add_cancel]
  have hn : ‖w‖ = 1 := by nlinarith [norm_nonneg w]
  refine ⟨⟨w, mem_sphere_zero_iff_norm.mpr hn⟩, ?_⟩
  change b * Real.sqrt (a/b)^2 = a
  rw [Real.sq_sqrt lo, mul_div_cancel₀ _ hb.ne']

theorem possible (p : Cube) (v : ℕ → ℝ) :
    (∃ s ∈ paired p, outgoing s = v) ↔ ∀ n, v n ∈ Set.Icc 0 (barrier p n) := by
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact bounds hs
  · intro hv
    have hp (n : ℕ) : 0 < barrier p n := mul_pos (by norm_num) (pow_pos (pos p n) 2)
    choose z hz using fun n => phase (hp n) (hv n)
    exact ⟨realise p z, compatible p z, funext (fun n => (cost p z n).trans (hz n))⟩

theorem zero_dial (n : ℕ) : barrier 0 n = (1/2 : ℝ) * (1/4 : ℝ)^n := by
  have hz : tape 0 n false = 0 := by simp [tape, ScatterArc.arc]
  rw [← cell 0 n]
  norm_num [ScatterGate.sq, barrier, μ, ScatterSplit.means, avg, hz]
  ring

end
end DeepThought.ScatterLoads
