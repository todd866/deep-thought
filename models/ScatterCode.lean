import ScatterConsensus
import ScatterVotes

/-! A strict sign is a binary reading of the finite assembly. The same
time bound works for all its coordinates. It may depend on the initial
state, including the incoming line. No tie-breaking rule is assumed. -/
namespace DeepThought.ScatterCode
open Filter Topology ScatterGate ScatterLine ScatterConsensus ScatterVotes
noncomputable section

variable {ι : Type} [Fintype ι] [Nonempty ι]

def Agrees (s : State ι) (d : ℝ) : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, ∀ i, 0 < d * (step^[n] s).1 i

/-- Even one unanimous strict reading must have the sign of the initial mean. -/
theorem snapshot (s : State ι) (d : ℝ) (n : ℕ) (h : ∀ i, 0 < d * (step^[n] s).1 i) :
    0 < d * avg s.1 := by
  have hp : 0 < ∑ i, d * (step^[n] s).1 i :=
    Finset.sum_pos (fun i _ => h i) Finset.univ_nonempty
  rw [← Finset.mul_sum, ← card_avg, mean, mul_left_comm] at hp
  exact pos_of_mul_pos_right hp (Nat.cast_nonneg _)

/-- A finite sum of squared incoming amplitudes suffices. There is no
condition on the already emitted half of the line. -/
theorem agrees_iff {s : State ι} (h : finiteLine s.2.1) (d : ℝ) :
    Agrees s d ↔ 0 < d * avg s.1 := by
  constructor
  · rintro ⟨N, hN⟩
    exact snapshot s d N (hN N le_rfl)
  · intro hd
    apply eventually_atTop.mp
    apply eventually_all.mpr
    intro i
    have hi := tendsto_pi_nhds.mp (assembly h) i
    exact (hi.const_mul d).eventually (lt_mem_nhds hd)

theorem strict_sign {s : State ι} (h : finiteLine s.2.1) (hm : avg s.1 ≠ 0) :
    Agrees s (avg s.1) :=
  (agrees_iff h _).mpr (mul_self_pos.mpr hm)

/-- A tie cannot produce even a transient unanimous strict sign. -/
theorem zero_mean {s : State ι} (hm : avg s.1 = 0) (n : ℕ) :
    (¬ ∀ i, 0 < (step^[n] s).1 i) ∧ (¬ ∀ i, (step^[n] s).1 i < 0) := by
  constructor
  · intro h
    have hp := snapshot s 1 n (by simpa using h)
    simp [hm] at hp
  · intro h
    have hp := snapshot s (-1) n (by simpa using h)
    simp [hm] at hp

theorem positive_iff (b : ι → Bool) (u o : Line ι) (hu : finiteLine u) :
    Agrees (encode b, u, o) 1 ↔ Fintype.card ι < 2 * positives b := by
  rw [agrees_iff (s := (encode b, u, o)) hu, one_mul, majority]

theorem negative_iff (b : ι → Bool) (u o : Line ι) (hu : finiteLine u) :
    Agrees (encode b, u, o) (-1) ↔ 2 * positives b < Fintype.card ι := by
  rw [agrees_iff (s := (encode b, u, o)) hu, neg_one_mul, neg_pos, minority]

/-- The assembly starts from c. Its eventual sign agrees with the
uncorrupted b whenever the original vote margin exceeds twice the budget. -/
theorem robust_majority {b c : ι → Bool} {k : ℕ} (hk : flips b c ≤ k)
    (gap : 2 * (k : ℝ) < |2 * (positives b : ℝ) - Fintype.card ι|)
    (u o : Line ι) (hu : finiteLine u) :
    Agrees (encode c, u, o) (avg (encode b)) := by
  rw [agrees_iff (s := (encode c, u, o)) hu]
  exact robust hk gap

/-- For a uniform word, strict recovery holds exactly below half corruption. -/
theorem uniform_iff [DecidableEq ι] (a : Bool) (s : Finset ι)
    (u o : Line ι) (hu : finiteLine u) :
    Agrees (encode (reversed a s), u, o) (if a then 1 else -1) ↔
      2 * s.card < Fintype.card ι := by
  rw [agrees_iff (s := (encode (reversed a s), u, o)) hu]
  exact uniform a s

theorem binary_tie (b : ι → Bool) (hb : 2 * positives b = Fintype.card ι)
    (u o : Line ι) (n : ℕ) :
    (¬ ∀ i, 0 < (step^[n] (encode b, u, o)).1 i) ∧
      (¬ ∀ i, (step^[n] (encode b, u, o)).1 i < 0) :=
  zero_mean (s := (encode b, u, o)) ((tie b).mpr hb) n

end
end DeepThought.ScatterCode
