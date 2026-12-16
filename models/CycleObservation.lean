import CycleTopology
import CycleEnergy
import ObservationTail

/-! The topology belongs to the entire response law. A single nonzero
drive gives exactly the same full real-valued trajectory at every rotor.
Each block carries the same energy under both signs. -/
namespace DeepThought.CycleObservation
open Real CycleTower CycleBlock CycleDrive CycleEnergy CycleTopology
noncomputable section

def standard : Input := fun j => testInput (width j)

theorem width_bound (j : ℕ) : 2 ≤ width j := by
  have := large j
  unfold width
  omega

theorem equal_energy (a b : Bits) :
    2 < testTotal width a ∧ testTotal width a ≤ 4 ∧ testTotal width a = testTotal width b :=
  test_total width width_bound a b

def closing (b : Bits) (j : ℕ) (t : ℝ) : Circle :=
  evolve b standard t 1 j (Fin.last (width j))

theorem closing_formula (b : Bits) (j : ℕ) (t : ℝ) :
    closing b j t = if b j then (Circle.exp (2 * π * t))⁻¹ else Circle.exp (2 * π * t) := by
  have h := test_input (width j) (le_trans (by decide) (width_bound j))
  simp only [closing, evolve, drive_formula, Pi.one_apply, mul_one, standard, last_rate,
    h.1, h.2.1]
  cases b j <;> simp [Circle.exp_neg]

/-- The observer sees every labelled component, continuously in time.
The initial phases are all 1. Only the real part is kept. -/
def record (b : Bits) (t : ℝ) (j : ℕ) (i : Fin (width j + 1)) : ℝ :=
  (evolve b standard t 1 j i : ℂ).re

theorem same_record (a b : Bits) : record a = record b := by
  funext t j i
  induction i using Fin.lastCases with
  | last =>
    change (closing a j t : ℂ).re = (closing b j t : ℂ).re
    rw [closing_formula, closing_formula]
    cases a j <;> cases b j <;> simp only [Bool.false_eq_true, ↓reduceIte, Circle.coe_inv_eq_conj, Complex.conj_re]
  | cast i => simp only [record, evolve, drive_formula, other_rate]

/-- Sampling the missing quadrature once at a quarter period recovers
the chosen sign with unit margin, using exactly the same drive. -/
theorem read_sign (b : Bits) (j : ℕ) :
    (closing b j (1/4) : ℂ).im = if b j then -1 else 1 := by
  rw [closing_formula, show 2 * π * (1 / 4) = π / 2 by ring]
  have eq : (Circle.exp (π/2) : ℂ) = Complex.I := by
    simp only [Circle.coe_exp, Complex.ofReal_div, Complex.ofReal_ofNat,
      Complex.exp_pi_div_two_mul_I]
  cases b j <;> simp [eq]

def suffix (N : ℕ) (bits : Bits) : Bits :=
  fun j => if j < N then true else bits (j - N)

/-- Choose any fixed continuous sensor, even one depending on every
phase. For every tolerance there is a whole binary family whose members
are uniformly close under that sensor on all common drives, starts and
times. Their partitions are inequivalent under arbitrary homeomorphisms. -/
theorem bounded_family {Y : Type} [MetricSpace Y] (read : State → Y) (hc : Continuous read)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ a b : Bits,
      (SameFibres (suffix N a) (suffix N b) ↔ a = b) ∧
      record (suffix N a) = record (suffix N b) ∧
      testTotal width (suffix N a) = testTotal width (suffix N b) ∧
      ∀ y t u, dist (read (evolve (suffix N a) y t u))
        (read (evolve (suffix N b) y t u)) < ε := by
  obtain ⟨N, hn⟩ := ObservationTail.uniform_tail read hc hε
  refine ⟨N, fun a b => ⟨?_, same_record _ _, (equal_energy _ _).2.2, ?_⟩⟩
  · rw [classification]
    refine ⟨fun h => ?_, fun h => by rw [h]⟩
    funext i
    simpa [suffix] using congrFun h (i + N)
  · intro y t u
    apply hn
    intro j hj
    simp [evolve, suffix, hj]

end
end DeepThought.CycleObservation
