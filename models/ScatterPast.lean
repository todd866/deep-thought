import ScatterSymbols

/-! A closed copy of Cantor space over one exact past record.
Both visible coordinates have always been zero. Starting on the next
tick a fixed sign test gives the chosen word. The hidden line already
contains this information. Every choice has the same squared amplitude,
even cell by cell. -/
namespace DeepThought.ScatterPast
open Function ScatterGate ScatterLine ScatterConsensus ScatterSymbols
noncomputable section

def value (b : Word) : ℕ → ℝ
  | 0 => 0
  | n+1 => if b n then (1/2 : ℝ)^n else -(1/2 : ℝ)^n

def tape (b : Word) : Line Bool := fun n i =>
  if i then (5/2)*value b (n+1) else (3/2)*value b n

def seed (b : Word) : State Bool := (0, tape b, 0)

theorem past (b : Word) (n : ℕ) : (undo^[n] (seed b)).1 = 0 ∧
    (undo^[n] (seed b)).2.2 = 0 := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    rw [iterate_succ_apply', undo, ih.1, ih.2]
    refine ⟨?_, rfl⟩
    funext i
    simp [visible, err, avg]

theorem future (b : Word) (n : ℕ) : (step^[n] (seed b)).1 true = value b n := by
  have hm : avg (seed b).1 = 0 := by simp [seed, avg]
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := recurrence (seed b) true n
    simp only [err, mean, hm, sub_zero, ih] at h
    have input : avg ((seed b).2.1 n) = (5/4)*value b (n+1) + (3/4)*value b n := by
      simp [seed, avg, tape]
      ring
    rw [input] at h
    rw [h]
    change 3/5 * value b n + 4/5 * (5/2 * value b (n+1) - _) = _
    ring

theorem decode (b : Word) (n : ℕ) : decide (0 < (step^[n+1] (seed b)).1 true) = b n := by
  rw [future, value]
  cases b n <;> simp

private theorem amp (b : Word) (n : ℕ) : (value b (n+1))^2 = (1/4 : ℝ)^n := by
  rw [value, show (1/4 : ℝ) = (1/2 : ℝ)^2 by norm_num]
  split <;> simp only [neg_sq, ← pow_mul, Nat.mul_comm n]

theorem same_cell (b c : Word) (n : ℕ) : ScatterGate.sq (tape b n) = ScatterGate.sq (tape c n) := by
  simp only [ScatterGate.sq, Fintype.sum_bool, tape, Bool.false_eq_true, ↓reduceIte, mul_pow, amp]
  cases n with
  | zero => rfl
  | succ n => rw [amp, amp]

private theorem sum_amp (b : Word) : HasSum (fun n => (value b n)^2) (4/3 : ℝ) := by
  apply (hasSum_nat_add_iff' 1).mp
  simp only [amp, Finset.sum_range_one, show value b 0 = 0 by rfl, zero_pow (by decide : 2 ≠ 0), sub_zero]
  convert hasSum_geometric_of_lt_one (r := (1/4 : ℝ)) (by norm_num) (by norm_num) using 1
  norm_num

theorem budget (b : Word) : FiniteEnergy (seed b) ∧ total (seed b) = 34/3 := by
  have next : HasSum (fun n => (value b (n+1))^2) (4/3 : ℝ) := by
    simpa [value] using (hasSum_nat_add_iff' 1).mpr (sum_amp b)
  have h : HasSum (fun n => ScatterGate.sq (tape b n)) (34/3 : ℝ) := by
    have u := (next.mul_left ((5/2 : ℝ)^2)).add ((sum_amp b).mul_left ((3/2 : ℝ)^2))
    norm_num [ScatterGate.sq, tape, Fintype.sum_bool, mul_pow] at u ⊢
    exact u
  have ho : finiteLine (0 : Line Bool) := by simp [finiteLine, ScatterGate.sq]
  refine ⟨⟨h.summable, ho⟩, ?_⟩
  have hs : stored (tape b) = 34/3 := h.tsum_eq
  have hz : stored (0 : Line Bool) = 0 := by simp [stored, ScatterGate.sq]
  simp [total, seed, hs, hz, ScatterGate.sq]

theorem embedding : Topology.IsClosedEmbedding seed := by
  have hv (n : ℕ) : Continuous (fun b => value b n) := by
    cases n with
    | zero => exact continuous_const
    | succ n =>
      have hc : Continuous (fun i : Bool => if i then (1/2 : ℝ)^n else -(1/2 : ℝ)^n) :=
        continuous_of_discreteTopology
      exact hc.comp (continuous_apply n)
  have ht : Continuous tape := by
    refine continuous_pi fun n => continuous_pi fun i => ?_
    cases i
    · exact continuous_const.mul (hv n)
    · exact continuous_const.mul (hv (n+1))
  have hc : Continuous seed := continuous_const.prodMk (ht.prodMk continuous_const)
  apply hc.isClosedEmbedding
  intro b c h
  funext n
  rw [← decode b n, ← decode c n, h]

end
end DeepThought.ScatterPast
