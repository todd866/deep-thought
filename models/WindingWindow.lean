import ObservationTail
import WindingWeights

/-! A fixed continuous sensor can depend on the entire countable tower.
Changing high enough modes is uniformly hard to see, for all times and
starting phases at once. This uses the product topology on the phases. -/
namespace DeepThought.WindingWindow
open Filter Topology WindingTower WindingWeights TwistRecord
noncomputable section

variable {Y : Type} [MetricSpace Y]

/-- Compactness makes insensitivity to the tail uniform over all inputs. -/
theorem uniform_tail (read : Phases → Y) (hc : Continuous read) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ z w : Phases, (∀ j < N, z j = w j) → dist (read z) (read w) < ε := by
  exact ObservationTail.uniform_tail read hc hε

/-- Keep the first N pairs fixed. The two channels in each pair exchange
coefficients 2 and 3. The powers of two separate all channel magnitudes. -/
def choice (N : ℕ) (bits : ℕ → Bool) (j : ℕ) : Bool :=
  if j < N then true else bits (j - N)

def coefficient (b : Bool) (i : ℕ) : ℤ :=
  if (i % 2 = 0 ↔ b = true) then 3 else 2

def modes (N : ℕ) (bits : ℕ → Bool) : Wind :=
  fun i => coefficient (choice N bits (i / 2)) i * 2^i

def rotorInertia (i : ℕ) : ℝ := (1/2 : ℝ) ^ (i / 2) / (2^i)^2 / 13

def pairEnergy (A : Wind) (j : ℕ) : ℝ :=
  energy rotorInertia A (2*j) + energy rotorInertia A (2*j+1)

def run (A : Wind) (y t : ℕ → ℝ) (z : Phases) : Phases :=
  fun j => flow (A j) (y j) (t j) (z j)

private lemma single_cost (N : ℕ) (a : ℕ → Bool) (i : ℕ) :
    energy rotorInertia (modes N a) i = (1/2 : ℝ)^(i/2) *
      (coefficient (choice N a (i/2)) i : ℝ)^2 / 13 := by
  unfold energy rotorInertia modes
  push_cast
  field_simp

theorem equal_cost (N : ℕ) (a : ℕ → Bool) : HasSum (pairEnergy (modes N a)) 2 := by
  have cost : pairEnergy (modes N a) = fun j => (1/2 : ℝ)^j := by
    funext j
    rw [pairEnergy, single_cost, single_cost, show 2*j / 2 = j by omega,
      show (2*j+1) / 2 = j by omega]
    cases h : choice N a j <;>
      norm_num [coefficient, show 2*j % 2 = 0 by omega, show (2*j+1) % 2 = 1 by omega] <;> ring
  rw [cost]
  convert hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) using 1
  norm_num

private lemma band (N : ℕ) (a : ℕ → Bool) (i : ℕ) :
    2 * (2 : ℤ)^i ≤ modes N a i ∧ modes N a i < 2 * 2^(i+1) := by
  have p : (0 : ℤ) < 2^i := by positivity
  unfold modes coefficient
  rw [pow_succ]
  split <;> constructor <;> linarith

private lemma apart {i j : ℕ} (N : ℕ) (a b : ℕ → Bool) (h : i < j) :
    |modes N a i| < |modes N b j| := by
  have hi := band N a i
  have hj := band N b j
  rw [abs_of_nonneg (le_trans (by positivity) hi.1), abs_of_nonneg (le_trans (by positivity) hj.1)]
  exact hi.2.trans_le ((mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) h) (by decide : (0:ℤ) ≤ 2)).trans hj.1)

/-- Even independently reversing directions and permuting channels cannot
account for two different tails. Inclusion of the magnitude sets suffices. -/
theorem magnitudes (N : ℕ) (a b : ℕ → Bool)
    (h : ∀ i, ∃ j, |modes N a i| = |modes N b j|) : a = b := by
  have matching (i : ℕ) : modes N a i = modes N b i := by
    obtain ⟨j, hj⟩ := h i
    have eq : i = j := by
      rcases lt_trichotomy i j with lt | eq | gt
      · exact ((apart N a b lt).ne hj).elim
      · exact eq
      · exact ((apart N b a gt).ne hj.symm).elim
    subst j
    rwa [abs_of_nonneg (le_trans (by positivity) (band N a i).1),
      abs_of_nonneg (le_trans (by positivity) (band N b i).1)] at hj
  funext j
  have eq := matching (2 * (j + N))
  unfold modes at eq
  have hc := mul_right_cancel₀ (by positivity : (2:ℤ) ^ (2 * (j+N)) ≠ 0) eq
  rw [show 2 * (j + N) / 2 = j + N by omega] at hc
  cases ha : a j <;> cases hb : b j <;> simp [coefficient, choice, ha, hb] at hc ⊢

theorem independent (N : ℕ) (a b : ℕ → Bool) :
    Gauge (modes N a) (modes N b) ↔ a = b := by
  rw [gauge_exact]
  refine ⟨fun h => magnitudes N a b (fun i => ⟨i, by rw [h]⟩), ?_⟩
  rintro rfl
  rfl

/-- One cutoff works for every pair of binary tails and every common control.
The energy calculation is only for the unit drive, where y = 1 on each rotor. -/
theorem hidden_family (read : Phases → Y) (hc : Continuous read) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, (∀ a, HasSum (pairEnergy (modes N a)) 2) ∧
      (∀ a b, Gauge (modes N a) (modes N b) ↔ a = b) ∧
      ∀ a b y t z, dist (read (run (modes N a) y t z)) (read (run (modes N b) y t z)) < ε := by
  obtain ⟨N, hn⟩ := uniform_tail read hc hε
  refine ⟨N, equal_cost N, independent N, ?_⟩
  intro a b y t z
  apply hn
  intro j hj
  simp [run, modes, choice, show j / 2 < N by omega]

/-- A thresholded real sensor gives the identical bit wherever the reference
is at least ε away from the threshold. Apply separately at every commit. -/
theorem stable_commit (read : Phases → ℝ) (hc : Continuous read) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ a b y t z, ε ≤ |read (run (modes N a) y t z)| →
      decide (0 ≤ read (run (modes N a) y t z)) = decide (0 ≤ read (run (modes N b) y t z)) := by
  obtain ⟨N, _, _, near⟩ := hidden_family read hc hε
  refine ⟨N, ?_⟩
  intro a b y t z ha
  have h := near a b y t z
  rw [Real.dist_eq, abs_lt] at h
  apply decide_eq_decide.mpr
  rcases le_total 0 (read (run (modes N a) y t z)) with pos | neg
  · rw [abs_of_nonneg pos] at ha
    exact iff_of_true pos (by linarith)
  · rw [abs_of_nonpos neg] at ha
    exact iff_of_false (by linarith) (by linarith)

/-- Change the sensor to read just one chosen channel. A half-period of
the underlying power of two gives opposite phases for its two coefficients. -/
theorem direct_read (N : ℕ) (a : ℕ → Bool) (j : ℕ) :
    let i := 2 * (j + N)
    flow (modes N a i) 1 (1 / 2^(i+1)) 1 =
      if a j then Circle.exp Real.pi else 1 := by
  intro i
  have phase : 2 * Real.pi * (modes N a i : ℝ) * (1 / 2^(i+1)) * 1 =
      Real.pi * (coefficient (choice N a (i / 2)) i : ℝ) := by
    unfold modes
    push_cast
    rw [pow_succ]
    field_simp
  rw [flow_formula, phase, mul_one]
  have ix : i / 2 = j + N := by unfold i; omega
  have even : i % 2 = 0 := by unfold i; omega
  rw [ix]
  cases ha : a j <;> simp [choice, coefficient, even, ha]
  · rw [Circle.exp_eq_one]
    exact ⟨1, by push_cast; ring⟩
  · rw [Circle.exp_eq_exp]
    exact ⟨1, by push_cast; ring⟩

end
end DeepThought.WindingWindow
