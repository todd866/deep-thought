import ScatterHistory

/-! A sign test can carry any prescribed binary stream while its analogue
input tends to zero. A fixed positive margin forbids this at finite
energy. The signs are encoded in the starting state. -/
namespace DeepThought.ScatterSymbols
open Filter Topology ScatterGate ScatterLine ScatterConsensus ScatterHistory
noncomputable section

abbrev Word := ℕ → Bool

def Trace (s : State Bool) (b : Word) (r : ℕ → ℝ) : Prop :=
  avg s.1 = 0 ∧ ∀ n, r n ≤ (if b n then 1 else -1 : ℝ) * (step^[n] s).1 true

def signed (b : Word) (r : ℕ → ℝ) : Line Bool :=
  fun n i => if b n = i then r n else -r n

theorem neutral (b : Word) (r : ℕ → ℝ) (n : ℕ) : avg (signed b r n) = 0 := by
  cases h : b n <;> simp [avg, signed, h]

theorem code (b : Word) (r : ℕ → ℝ) (s : State Bool)
    (h : ∀ n, (step^[n] s).1 = signed b r n) : Trace s b r := by
  constructor
  · exact (congrArg avg (h 0)).trans (neutral b r 0)
  intro n
  rw [h]
  cases e : b n <;> simp [signed, e]

/-- Exact trade-off for even one observed coordinate at zero mean.
The envelope is prescribed pointwise, with no statistical assumptions. -/
theorem margin_iff (b : Word) (r : ℕ → ℝ) (hr : ∀ n, 0 ≤ r n) :
    (∃ s, FiniteEnergy s ∧ Trace s b r) ↔ Summable (fun n => (r n)^2) := by
  constructor
  · rintro ⟨s, hs, hm, h⟩
    have hx := ((realizable (fun n => (step^[n] s).1)).mp ⟨s, hs, fun _ => rfl⟩).2 true
    simp only [err, mean, hm, sub_zero] at hx
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_) hx
    have bound := pow_le_pow_left₀ (hr n) (h n) 2
    cases e : b n <;> simpa [e] using bound
  · intro h
    have eq : ∀ n, avg (signed b r n) = avg (signed b r 0) := by simp [neutral]
    have sq (i : Bool) (n : ℕ) : (err (signed b r n) i)^2 = (r n)^2 := by
      rw [err, neutral, sub_zero, signed]
      split <;> simp
    obtain ⟨s, hs, hx⟩ := (realizable (signed b r)).mpr
      ⟨eq, fun i => by simp only [sq i]; exact h⟩
    exact ⟨s, hs, code b r s hx⟩

/-- No fixed positive tolerance works forever on the neutral assembly. -/
theorem fixed_margin (b : Word) {ε : ℝ} (hε : 0 < ε) :
    ¬ ∃ s, FiniteEnergy s ∧ Trace s b (fun _ => ε) := by
  rw [margin_iff _ _ (fun _ => hε.le)]
  intro h
  exact (pow_pos hε 2).ne (tendsto_nhds_unique h.tendsto_atTop_zero tendsto_const_nhds)

theorem all_words (b : Word) : ∃ s : State Bool, FiniteEnergy s ∧
    avg s.1 = 0 ∧ ∀ n, (step^[n] s).1 true = if b n then (1/2 : ℝ)^n else -(1/2 : ℝ)^n := by
  let v := signed b (fun n => (1/2 : ℝ)^n)
  have eq : ∀ n, avg (v n) = avg (v 0) := by simp [v, neutral]
  have hs (i : Bool) : Summable (fun n => (err (v n) i)^2) := by
    have sq (n : ℕ) : (err (v n) i)^2 = ((1/2 : ℝ)^2)^n := by
      unfold v
      rw [err, neutral, sub_zero, signed]
      split <;> simp only [neg_sq, ← pow_mul, Nat.mul_comm n]
    simp only [sq]
    exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨s, hf, hx⟩ := (realizable v).mpr ⟨eq, hs⟩
  exact ⟨s, hf, (congrArg avg (hx 0)).trans (neutral _ _ _), fun n => by rw [hx]; rfl⟩

end
end DeepThought.ScatterSymbols
