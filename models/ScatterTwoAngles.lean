import ScatterTwin

/-! Whenever two adjacent windows overlap, the two angles admit a
simultaneous continuous section. A concrete dial setting attains two. -/
namespace DeepThought.ScatterTwoAngles
open ScatterCube ScatterSplit ScatterScans ScatterTriple ScatterTwin ScatterBand
open ScatterPhase (signal)
noncomputable section

abbrev Two := Circle × Circle
variable {p : Cube} {k : ℕ} {δ : ℝ}

def write (a : low p k ≤ δ) (b : low p (k+1) ≤ δ) : C(Two, ↥(both p δ δ)) :=
  ⟨fun z => ⟨_, fits a b z⟩, ((continuous_put _).comp (continuous_twin p k)).subtype_mk _⟩

def read (a : δ < high p k) (b : δ < high p (k+1)) : C(↥(both p δ δ), Two) :=
  ⟨fun s => (phase a s, phase b s), (phase a).continuous.prodMk (phase b).continuous⟩

theorem same (h : δ < high p k) {s t : ↥(both p δ δ)}
    (e : signal (k+2) s.val = signal (k+2) t.val) : phase h s = phase h t := by
  apply Circle.ext
  change signal (k+2) s.val / (‖signal (k+2) s.val‖ : ℂ) =
    signal (k+2) t.val / (‖signal (k+2) t.val‖ : ℂ)
  rw [e]

theorem independent (a : low p k ≤ δ) (b : low p (k+1) ≤ δ)
    (c : δ < high p k) (d : δ < high p (k+1)) :
    Function.LeftInverse (read c d) (write a b) := by
  intro z
  apply Prod.ext
  · apply Eq.trans (same c ?_) (ScatterBand.recover a c z.1)
    change signal (k+2) (put (seed p) (twin p k z)) =
      signal (k+2) (put (seed p) (one p k z.1))
    rw [signal, signal, readback, readback]
    simp only [ScatterPairs.mode, twin, show (k+2)%2 = k%2 by omega, ↓reduceIte]
  · apply Eq.trans (same d ?_) (ScatterBand.recover b d z.2)
    change signal (k+1+2) (put (seed p) (twin p k z)) =
      signal (k+1+2) (put (seed p) (one p (k+1) z.2))
    rw [signal, signal, readback, readback]
    simp only [ScatterPairs.mode, twin, show (k+1+2)%2 ≠ k%2 by omega, ↓reduceIte]

theorem attained :
    let X := ↥(both ScatterBandCount.setting (9/640) (9/640))
    ∃ f : C(Two, X), ∃ g : C(X, Two), Function.LeftInverse g f := by
  obtain ⟨a, c⟩ := (sharp _ _ _).mp ScatterBandCount.overlap.1
  obtain ⟨b, d⟩ := (sharp _ _ _).mp ScatterBandCount.overlap.2
  exact ⟨write a b, read c d, independent a b c d⟩

end
end DeepThought.ScatterTwoAngles
