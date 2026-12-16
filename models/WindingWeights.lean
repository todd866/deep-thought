import WindingTower
import Mathlib.Analysis.SpecificLimits.Basic

/-! Conditional energy accounting. At transverse location 1/q and one return
per unit time, an invisible winding q*k traverses k turns per unit time.
For freely rotating classical rotors, divide kinetic energy by 2π² so that
each contribution is inertia times squared turns per unit time. No reservoir,
dissipation, readout cost or gravitational field enters this definition. -/
namespace DeepThought.WindingWeights
open WindingTower CommitTape Finset
noncomputable section

def winding (q : ℤ) (k : Wind) : Wind := fun i => q * k i

def energy (I : ℕ → ℝ) (k : Wind) (j : ℕ) : ℝ := I j * (k j : ℝ)^2

theorem invisible {q : ℤ} (hq : 0 < q) (k : Wind) (tape : Tape) :
    records q (winding q k) tape = records q 0 tape := by
  apply (records_iff hq _ _ tape).mpr
  intro i
  exact ⟨k i, by simp [winding]⟩

/-- Every active hidden turn costs at least one inertia floor in these units. -/
theorem floor_bound {I : ℕ → ℝ} {c : ℝ} (hc : 0 < c) (floor : ∀ j, c ≤ I j)
    (k : Wind) (s : Finset ℕ) (active : ∀ j ∈ s, k j ≠ 0) :
    s.card * c ≤ ∑ j ∈ s, energy I k j := by
  rw [← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro j hj
  have h : (1 : ℝ) ≤ |(k j : ℝ)| := by exact_mod_cast (Int.one_le_abs (active j hj))
  have sq : (1 : ℝ)^2 ≤ (k j : ℝ)^2 := sq_le_sq.mpr (by simpa using h)
  exact (floor j).trans (le_mul_of_one_le_right (hc.le.trans (floor j)) (by simpa using sq))

theorem finite_support {I : ℕ → ℝ} {c budget : ℝ} (hc : 0 < c)
    (floor : ∀ j, c ≤ I j) (k : Wind)
    (cap : ∀ s : Finset ℕ, ∑ j ∈ s, energy I k j ≤ budget) :
    {i | k i ≠ 0}.Finite := by
  by_contra infinite
  obtain ⟨n, hn⟩ := exists_nat_gt (budget/c)
  obtain ⟨s, sub, size⟩ := Set.Infinite.exists_subset_card_eq (show {i | k i ≠ 0}.Infinite from infinite) n
  have upper := (floor_bound hc floor k s (fun _ hj => sub hj)).trans (cap s)
  rw [size] at upper
  exact (not_lt.mpr upper) ((div_lt_iff₀ hc).mp hn)

def inertia (j : ℕ) : ℝ := (1/8 : ℝ)^j

def turns (b : ℕ → Bool) : Wind := fun j => if b j then (2:ℤ)^j else -(2:ℤ)^j

theorem cost (b : ℕ → Bool) (j : ℕ) : energy inertia (turns b) j = (1/2 : ℝ)^j := by
  have mag : ((turns b j : ℝ))^2 = ((2:ℝ)^j)^2 := by
    unfold turns
    split <;> simp
  rw [energy, mag, inertia, ← pow_mul, Nat.mul_comm j, pow_mul, ← mul_pow]
  norm_num

theorem total (b : ℕ → Bool) : HasSum (energy inertia (turns b)) 2 := by
  have eq : energy inertia (turns b) = fun j => (1/2 : ℝ)^j := funext (cost b)
  rw [eq]
  convert hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) using 1
  norm_num

theorem distinct {q : ℤ} (hq : 0 < q) (a b : ℕ → Bool) :
    Gauge (winding q (turns a)) (winding q (turns b)) ↔ a = b := by
  rw [gauge_exact]
  constructor
  · intro eq
    funext j
    have h : turns a j = turns b j := mul_left_cancel₀ hq.ne' (congrFun eq j)
    have pos : (0:ℤ) < 2^j := by positivity
    cases ha : a j <;> cases hb : b j <;> simp [turns, ha, hb] at h ⊢ <;> omega
  · rintro rfl
    rfl

end
end DeepThought.WindingWeights
