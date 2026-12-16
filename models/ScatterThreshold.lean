import ScatterObstruction

/-! Exact tolerance at which the sparse chain of contradictory readings
can be reconciled. A linear ramp of outgoing loads attains the bound. -/
namespace DeepThought.ScatterThreshold
open ScatterLine ScatterCube ScatterTorus ScatterRepeat ScatterObstruction
noncomputable section

def threshold (k : ℕ) : ℝ := amount k / ((k : ℝ) + 2)

def Within (p : Cube) (k : ℕ) (ε : ℝ) (s : State Bool) : Prop :=
  |delta p s 0| ≤ ε ∧ (∀ i < k, |delta p s (2*i+1)| ≤ ε) ∧
  |delta p s (2*k+1) - amount k| ≤ ε

theorem necessary {p : Cube} {k : ℕ} {ε : ℝ} {s : State Bool}
    (h : s ∈ paired p) (a : Within p k ε s) : threshold k ≤ ε := by
  have bound (i : ℕ) (hi : i ≤ k) : outgoing s (2*i) ≤ ((i : ℝ) + 1)*ε := by
    induction i with
    | zero =>
      have q := (abs_le.mp a.1).1
      rw [junction h] at q
      norm_num
      linarith [nonneg s 1]
    | succ i ih =>
      have q := (abs_le.mp (a.2.1 i hi)).1
      rw [remote h] at q
      rw [Nat.mul_succ, Nat.cast_succ]
      linarith [ih (by omega)]
  have last := (abs_le.mp a.2.2).1
  rw [remote h] at last
  apply (div_le_iff₀ (by positivity : 0 < (k : ℝ) + 2)).mpr
  linarith [bound k le_rfl, nonneg s (2*k+2)]

def ramp (k n : ℕ) : ℝ :=
  if n % 2 = 0 ∧ n ≤ 2*k then ((n : ℝ)/2 + 1) * threshold k else 0

theorem positive (k : ℕ) : 0 < threshold k := by unfold threshold amount; positivity

theorem value (k : ℕ) : ((k : ℝ)+2)*threshold k = amount k :=
  mul_div_cancel₀ _ (by positivity : (k : ℝ)+2 ≠ 0)

theorem realise_ramp (p : Cube) (k : ℕ) : ∃ s ∈ paired p, outgoing s = ramp k := by
  apply (ScatterLoads.possible p _).mpr
  intro n
  have ht := positive k
  refine ⟨by unfold ramp; split <;> positivity, ?_⟩
  apply le_trans _ (ScatterTolerance.floor p n)
  unfold ramp
  split
  · rename_i h
    have hn : (n : ℝ) ≤ 2*k := by exact_mod_cast h.2
    apply le_trans (b := amount k)
    · rw [← value]
      exact mul_le_mul_of_nonneg_right (by linarith) ht.le
    · exact mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) h.2) (by norm_num)
  · positivity

theorem even (k i : ℕ) (h : i ≤ k) : ramp k (2*i) = ((i : ℝ)+1)*threshold k := by
  rw [ramp, ite_eq_left (by omega)]
  push_cast
  ring

theorem possible (p : Cube) (k : ℕ) (ε : ℝ) :
    (∃ s ∈ paired p, Within p k ε s) ↔ threshold k ≤ ε := by
  refine ⟨fun ⟨_, h, a⟩ => necessary h a, fun hi => ?_⟩
  obtain ⟨s, h, hs⟩ := realise_ramp p k
  have ht := positive k
  refine ⟨s, h, ?_, fun i hlt => ?_, ?_⟩
  · rw [junction h, hs, ramp, ramp, ite_eq_left (by omega), ite_eq_right (by omega)]
    simpa [abs_of_pos ht] using hi
  · rw [remote h, hs, even k i hlt.le, ← Nat.mul_succ, even k (i+1) hlt, Nat.cast_succ]
    apply abs_le.mpr
    constructor <;> linarith
  · rw [remote h, hs, even k k le_rfl, ramp, ite_eq_right (by omega), ← value]
    apply abs_le.mpr
    constructor <;> linarith

end
end DeepThought.ScatterThreshold
