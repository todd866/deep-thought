import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! A finite change to a natural clock is invisible to its three asymptotic
conditions. The construction raises one prescribed value and leaves the tail
unchanged. -/
namespace DeepThought.ClockFloor
open Filter Topology
noncomputable section

abbrev Clock := ℕ → ℕ

def upper (c : ℝ) (t : Clock) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∀ᶠ q : ℕ in atTop,
      (t q : ℝ) ≤ Real.exp ((c + ε) * Real.sqrt (Real.log q * Real.log (Real.log q)))

def subε (t : Clock) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    Tendsto (fun q => (t q : ℝ) / (q : ℝ) ^ ε) atTop (𝓝 0)

def asymptotic (c : ℝ) (t : Clock) : Prop :=
  Tendsto (fun q => Real.log (t q) /
    Real.sqrt (Real.log q * Real.log (Real.log q))) atTop (𝓝 c) ∧
  upper c t ∧ subε t

def raiseAt (t : Clock) (q₀ B : ℕ) : Clock :=
  fun q => if q = q₀ then max (t q) B else t q

theorem raiseAt_ge (t : Clock) (q₀ B q : ℕ) :
    t q ≤ raiseAt t q₀ B q := by
  by_cases h : q = q₀
  · simp [raiseAt, h]
  · simp [raiseAt, h]

theorem raiseAt_eq_of_lt (t : Clock) {q q₀ B : ℕ} (h : q₀ < q) :
    raiseAt t q₀ B q = t q := by
  rw [raiseAt, ite_eq_right (Nat.ne_of_gt h)]

theorem finite_change_eventually (t : Clock) (q₀ B : ℕ) :
    ∀ᶠ q : ℕ in atTop, raiseAt t q₀ B q = t q := by
  filter_upwards [eventually_ge_atTop (q₀ + 1)] with q hq
  exact raiseAt_eq_of_lt t (Nat.lt_of_lt_of_le (Nat.lt_succ_self q₀) hq)

theorem upper_raise {c : ℝ} {t : Clock} (q₀ B : ℕ) (h : upper c t) :
    upper c (raiseAt t q₀ B) := by
  intro ε hε
  filter_upwards [h ε hε, finite_change_eventually t q₀ B] with q hq heq
  simpa only [heq] using hq

theorem subε_raise {t : Clock} (q₀ B : ℕ) (h : subε t) :
    subε (raiseAt t q₀ B) := by
  intro ε hε
  apply (h ε hε).congr'
  filter_upwards [finite_change_eventually t q₀ B] with q heq
  exact heq ▸ rfl

theorem log_ratio_raise {c : ℝ} {t : Clock} (q₀ B : ℕ)
    (h : Tendsto (fun q => Real.log (t q) /
      Real.sqrt (Real.log q * Real.log (Real.log q))) atTop (𝓝 c)) :
    Tendsto (fun q => Real.log (raiseAt t q₀ B q) /
      Real.sqrt (Real.log q * Real.log (Real.log q))) atTop (𝓝 c) := by
  apply h.congr'
  filter_upwards [finite_change_eventually t q₀ B] with q heq
  exact heq ▸ rfl

theorem enlarge_preserves {c : ℝ} {t : Clock} (q₀ B : ℕ)
    (h : asymptotic c t) : asymptotic c (raiseAt t q₀ B) := by
  exact ⟨log_ratio_raise q₀ B h.1, upper_raise q₀ B h.2.1,
    subε_raise q₀ B h.2.2⟩

def RaisingMonotone (P : Clock → Prop) : Prop :=
  ∀ ⦃a b : Clock⦄, (∀ q, a q ≤ b q) → P a → P b

theorem raising_predicate {c : ℝ} {t : Clock} (q₀ B : ℕ)
    {P : Clock → Prop} (hP : RaisingMonotone P) (ht : asymptotic c t)
    (hp : P t) : asymptotic c (raiseAt t q₀ B) ∧ P (raiseAt t q₀ B) :=
  ⟨enlarge_preserves q₀ B ht, hP (raiseAt_ge t q₀ B) hp⟩

/-- Even with a fixed c, these conditions impose no finite upper bound
on the clock value at a specified size. They say nothing about tightness. -/
theorem no_pointwise_cap {c : ℝ} {t : Clock} {P : Clock → Prop}
    (hP : RaisingMonotone P) (ht : asymptotic c t) (hp : P t) (q₀ B : ℕ) :
    ∃ s : Clock, asymptotic c s ∧ P s ∧ B < s q₀ ∧ ∀ q > q₀, s q = t q := by
  obtain ⟨hs,ok⟩ := raising_predicate q₀ (B+1) hP ht hp
  refine ⟨_,hs,ok,?_, fun _ h => raiseAt_eq_of_lt t h⟩
  simp [raiseAt]

end
end DeepThought.ClockFloor
