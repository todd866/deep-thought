import TwistRecord

/-! A probe may use any real time, lifted transverse coordinate and initial
phase. Simultaneous returns need no spatial or temporal grid. -/
namespace DeepThought.WindingRecurrence
open Real Filter Topology TwistRecord
noncomputable section

structure Probe where
  y : ℝ
  t : ℝ
  start : Circle

def value (p : Probe) (n : ℤ) : Circle := flow n p.y p.t p.start
def signal (p : Probe) (n : ℤ) : ℝ := (value p n : ℂ).re
def reply (p : Probe) (n : ℤ) : Bool := bit (value p n)

private lemma gap {φ : ℕ → ℕ} (h : StrictMono φ) (j k : ℕ) :
    φ j + k ≤ φ (j + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have step := h (Nat.lt_succ_self (j + k))
    exact Nat.succ_le_of_lt (lt_of_le_of_lt ih step)

/-- A single sequence of arbitrarily high windings approximates every
coordinate in any countable list of phase readings, pointwise. -/
theorem recurrence {ι : Type} [Countable ι] (P : ι → Probe) (n : ℤ) :
    ∃ m : ℕ → ℤ, Tendsto m atTop atTop ∧
      ∀ i, Tendsto (fun j => value (P i) (m j)) atTop (𝓝 (value (P i) n)) := by
  let orbit : ℕ → ι → Circle := fun k i => Circle.exp (2 * π * k * (P i).t * (P i).y)
  obtain ⟨a, φ, hφ, h⟩ := CompactSpace.tendsto_subseq orbit
  let m : ℕ → ℤ := fun j => n + (φ (j + j) : ℤ) - (φ j : ℤ)
  refine ⟨m, tendsto_atTop.2 ?_, fun i => ?_⟩
  · intro b
    filter_upwards [eventually_ge_atTop (b - n).toNat] with j hj
    have bound := gap hφ j j
    dsimp only [m]
    omega
  · have hi := tendsto_pi_nhds.mp h i
    have hd : Tendsto (fun j : ℕ => j + j) atTop atTop :=
      tendsto_atTop_mono (fun j => Nat.le_add_right j j) tendsto_id
    have hj : Tendsto (fun j => orbit (φ (j + j)) i * (orbit (φ j) i)⁻¹ * value (P i) n)
        atTop (𝓝 (a i * (a i)⁻¹ * value (P i) n)) :=
      ((hi.comp hd).mul hi.inv).mul tendsto_const_nhds
    rw [mul_inv_cancel, one_mul] at hj
    refine hj.congr' (Eventually.of_forall fun j => ?_)
    dsimp only [orbit, value, m]
    rw [flow_formula, flow_formula, ← Circle.exp_neg, ← Circle.exp_add, ← mul_assoc,
      ← Circle.exp_add]
    push_cast
    congr 2
    ring

/-- Give the observer the entire countable stream of exact phases. Any
finite real upper estimate that is continuous at even one attainable stream,
relative to the set of attainable streams, must underestimate some winding. -/
theorem no_continuous_bound {ι : Type} [Countable ι] (P : ι → Probe) (n : ℤ)
    (upper : (ι → Circle) → ℝ)
    (hc : ContinuousWithinAt upper (Set.range (fun m : ℤ => fun i => value (P i) m))
      (fun i => value (P i) n)) :
    ∃ m : ℤ, upper (fun i => value (P i) m) < m := by
  let record : ℤ → ι → Circle := fun m i => value (P i) m
  obtain ⟨m, hm, hp⟩ := recurrence P n
  have ht : Tendsto (record ∘ m) atTop (𝓝[Set.range record] (record n)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_pi_nhds.mpr hp,
      Eventually.of_forall fun j => ⟨m j, rfl⟩⟩
  have hu : Tendsto (fun j => upper (record (m j))) atTop (𝓝 (upper (record n))) :=
    hc.tendsto.comp ht
  obtain ⟨b, hb⟩ := exists_int_gt (upper (record n))
  obtain ⟨j, hj, hbj⟩ := ((hu.eventually (gt_mem_nhds hb)).and
    (hm.eventually (eventually_ge_atTop b))).exists
  exact ⟨m j, hj.trans_le (by exact_mod_cast hbj)⟩

private lemma eventually_reply {p : Probe} {n : ℤ} {m : ℕ → ℤ}
    (h : Tendsto (fun j => value p (m j)) atTop (𝓝 (value p n)))
    (stable : signal p n ≠ 0) :
    ∀ᶠ j in atTop, reply p (m j) = reply p n := by
  have hs : Tendsto (fun j => signal p (m j)) atTop (𝓝 (signal p n)) :=
    ((Complex.continuous_re.comp continuous_subtype_val).tendsto _).comp h
  rcases lt_or_gt_of_ne stable with neg | pos
  · filter_upwards [hs.eventually (gt_mem_nhds neg)] with j hj
    change decide (0 ≤ signal p (m j)) = decide (0 ≤ signal p n)
    simp [not_le.mpr neg, not_le.mpr hj]
  · filter_upwards [hs.eventually (lt_mem_nhds pos)] with j hj
    change decide (0 ≤ signal p (m j)) = decide (0 ≤ signal p n)
    simp [pos.le, hj.le]

/-- A finite experiment of any positive precision cannot bound the winding.
Only the binary part requires the target to avoid the decision boundary. -/
theorem finite_probes {ι : Type} [Finite ι] (P : ι → Probe) (n B : ℤ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ m > B, ∀ i, dist (value (P i) m) (value (P i) n) < ε ∧
      (signal (P i) n ≠ 0 → reply (P i) m = reply (P i) n) := by
  obtain ⟨m, hm, hp⟩ := recurrence P n
  suffices ∀ᶠ j in atTop, ∀ i, dist (value (P i) (m j)) (value (P i) n) < ε ∧
      (signal (P i) n ≠ 0 → reply (P i) (m j) = reply (P i) n) by
    obtain ⟨j, hj, hj'⟩ := ((hm.eventually (eventually_gt_atTop B)).and this).exists
    exact ⟨m j, hj, hj'⟩
  refine eventually_all.mpr fun i => (Metric.tendsto_nhds.mp (hp i) ε hε).and ?_
  by_cases hs : signal (P i) n = 0
  · exact Eventually.of_forall fun _ h => (h hs).elim
  · exact (eventually_reply (hp i) hs).mono fun _ hj _ => hj

/-- A decision tree may choose a completely new experiment at each node. -/
def history (policy : List Bool → Probe) (n : ℤ) : ℕ → List Bool
  | 0 => []
  | k+1 =>
    let previous := history policy n k
    previous ++ [reply (policy previous) n]

/-- One escaping sequence works for every prefix on the actual path, up to
the first threshold tie. No regularity or computability of the policy is assumed. -/
theorem adaptive (policy : List Bool → Probe) (n : ℤ) :
    ∃ m : ℕ → ℤ, Tendsto m atTop atTop ∧
      ∀ k, (∀ j < k, signal (policy (history policy n j)) n ≠ 0) →
        ∀ᶠ l in atTop, history policy (m l) k = history policy n k := by
  obtain ⟨m, hm, hp⟩ := recurrence (fun j => policy (history policy n j)) n
  refine ⟨m, hm, ?_⟩
  intro k
  induction k with
  | zero => exact fun _ => Eventually.of_forall fun _ => rfl
  | succ k ih =>
    intro stable
    filter_upwards [ih (fun j hj => stable j (by omega)),
      eventually_reply (hp k) (stable k (Nat.lt_succ_self k))] with l heq hb
    simp only [history, heq, hb]

/-- Any finite upper bound returned at a stable leaf fails on the same leaf. -/
theorem no_bound (policy : List Bool → Probe) (n : ℤ) (k : ℕ)
    (stable : ∀ j < k, signal (policy (history policy n j)) n ≠ 0)
    (report : List Bool → ℤ) :
    ∃ m, history policy m k = history policy n k ∧ report (history policy m k) < m := by
  obtain ⟨m, hm, hp⟩ := adaptive policy n
  obtain ⟨l, hl, hb⟩ := ((hp k stable).and
    (hm.eventually (eventually_gt_atTop (report (history policy n k))))).exists
  exact ⟨m l, hl, hl.symm ▸ hb⟩

end
end DeepThought.WindingRecurrence
