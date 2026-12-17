import PulseReturn
import Mathlib.Tactic.GCongr

namespace DeepThought.PulseNoise
variable {ι : Type*}

def Ambiguous (p m : ι → ℝ) (ε : ℝ) : Prop :=
  ∃ y : ι → ℝ, (∀ i, |y i - p i| ≤ ε) ∧ (∀ i, |y i - m i| ≤ ε)

theorem midpoint (p m : ι → ℝ) (ε : ℝ) :
    Ambiguous p m ε ↔ ∀ i, |p i - m i| ≤ 2*ε := by
  constructor
  · rintro ⟨y,h,k⟩ i
    obtain ⟨a,b⟩ := abs_le.mp (h i)
    obtain ⟨c,d⟩ := abs_le.mp (k i)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro h
    refine ⟨fun i => (p i + m i)/2, ?_, ?_⟩ <;> intro i <;>
      obtain ⟨a,b⟩ := abs_le.mp (h i) <;>
      exact abs_le.mpr ⟨by dsimp; linarith, by dsimp; linarith⟩

theorem hidden (p m a r : ι → ℝ) (ε : ℝ)
    (tail : ∀ i, |p i - m i - a i| ≤ r i)
    (small : ∀ i, |a i| + r i ≤ 2*ε) : Ambiguous p m ε := by
  apply (midpoint p m ε).mpr
  intro i
  obtain ⟨b,c⟩ := abs_le.mp (tail i)
  obtain ⟨d,e⟩ := abs_le.mp (show |a i| ≤ 2*ε - r i by linarith [small i])
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem visible (p m : ι → ℝ) (ε : ℝ) (i : ι) (a r : ℝ)
    (tail : |p i - m i - a| ≤ r) (large : 2*ε + r < |a|) :
    ¬ Ambiguous p m ε := by
  intro h
  obtain ⟨b,c⟩ := abs_le.mp (tail)
  obtain ⟨d,e⟩ := abs_le.mp ((midpoint p m ε).mp h i)
  exact (not_le.mpr large) (abs_le.mpr ⟨by linarith, by linarith⟩)

theorem early (p m t : ι → ℝ) (window : ∀ i, 0 ≤ t i ∧ t i ≤ 1/20)
    (tail : ∀ i, |p i - m i - (t i)^6/12| ≤ (5*(t i)^2)^4/150) :
    Ambiguous p m (1/100000000) := by
  apply hidden p m _ _ _ tail
  intro i
  obtain ⟨a,b⟩ := window i
  rw [abs_of_nonneg (by positivity : 0 ≤ (t i)^6/12)]
  calc
    _ ≤ (1/20:ℝ)^6/12 + (5*(1/20:ℝ)^2)^4/150 := by gcongr
    _ ≤ _ := by norm_num

theorem later (p m : ι → ℝ) (i : ι)
    (tail : |p i - m i - (1/10:ℝ)^6/12| ≤ (5*(1/10:ℝ)^2)^4/150) :
    ¬ Ambiguous p m (1/100000000) := by
  apply visible p m _ i _ _ tail
  norm_num

end DeepThought.PulseNoise
