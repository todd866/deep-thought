import ScatterRepeat
import ScatterPhase

/-! Keep the first paired snapshot exact. A second snapshot of any
fixed positive absolute accuracy leaves a retract homeomorphic to
the whole countable torus. Delay the freely variable phases far enough
that their outgoing loads are below the error bound. -/
namespace DeepThought.ScatterResolution
open ScatterGate ScatterLine ScatterCube ScatterPairs ScatterTorus ScatterRepeat
noncomputable section

def relaxed (p : Cube) (δ : ℝ) : Set (State Bool) :=
  {s | s ∈ paired p ∧ ∀ n, |delta p s n| ≤ δ}

theorem zero (p : Cube) : relaxed p 0 = twice p := by
  ext s
  simp [relaxed, twice]

variable {p : Cube} {s : State Bool} {δ : ℝ}

theorem allowance (h : s ∈ paired p) (n : ℕ) : outgoing s n ≤ (1/4 : ℝ)^n := by
  rw [← h.2 n, loadAt]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem fits (h : s ∈ paired p) (hd : 0 ≤ δ) (h0 : outgoing s 0 = 0)
    (h1 : outgoing s 1 = 0) (small : ∀ n, outgoing s n ≤ δ) : s ∈ relaxed p δ := by
  refine ⟨h, fun n => ?_⟩
  cases n with
  | zero => simpa [junction h, h0, h1] using hd
  | succ i =>
    rw [remote h]
    exact abs_sub_le_iff.mpr
      ⟨(sub_le_self _ (nonneg s (i+2))).trans (small i),
       (sub_le_self _ (nonneg s i)).trans (small (i+2))⟩

def delay (N : ℕ) (z : Torus) : Torus := fun n => if n < N then 1 else z (n-N)

theorem continuous_delay (N : ℕ) : Continuous (delay N) := by
  refine continuous_pi fun n => ?_
  by_cases h : n < N
  · simpa only [delay, h, ↓reduceIte] using
      (continuous_const : Continuous (fun _ : Torus => (1 : Circle)))
  · simpa only [delay, h, ↓reduceIte] using
      (continuous_apply (n-N) : Continuous (fun z : Torus => z (n-N)))

theorem quiet (p : Cube) (z : Torus) {n N : ℕ} (hn : n < N) :
    outgoing (realise p (delay N z)) n = 0 := by
  simp [outgoing, realise, ScatterSplit.put, ScatterSplit.write, seed, err, avg, spin,
    delay, hn, ScatterGate.sq]

theorem delayed (p : Cube) (z : Torus) {N : ℕ} (hN : 2 ≤ N) (hd : 0 ≤ δ)
    (small : ∀ n ≥ N, (1/4 : ℝ)^n ≤ δ) : realise p (delay N z) ∈ relaxed p δ := by
  have h := compatible p (delay N z)
  refine fits h hd (quiet p z (by omega)) (quiet p z (by omega)) (fun n => ?_)
  rcases lt_or_ge n N with hn | hn
  · rw [quiet p z hn]
    exact hd
  · exact (allowance h n).trans (small n hn)

def restore (p : Cube) (δ : ℝ) (N : ℕ) : C(↥(relaxed p δ), Torus) where
  toFun s n := (classify p).symm ⟨s.val, s.property.1⟩ (n + N)
  continuous_toFun := by
    have c : Continuous (fun s : ↥(relaxed p δ) => (⟨s.val, s.property.1⟩ : ↥(paired p))) :=
      continuous_subtype_val.subtype_mk _
    exact continuous_pi fun n =>
      (continuous_apply (n + N)).comp ((classify p).symm.continuous.comp c)

/-- Unrestricted phases in all sufficiently distant pairs can still be
read back continuously from any compatible state. -/
theorem retract (p : Cube) (hd : 0 < δ) :
    ∃ f : C(Torus, ↥(relaxed p δ)), ∃ g : C(↥(relaxed p δ), Torus), Function.LeftInverse g f := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)
  obtain ⟨M, hM⟩ := (h.eventually (gt_mem_nhds hd)).exists_forall_of_atTop
  let N := M+2
  have ok (z : Torus) := delayed p z (N := N) (by unfold N; omega) hd.le
    (fun n hn => (hM n (by unfold N at hn; omega)).le)
  let f : C(Torus, ↥(relaxed p δ)) :=
    ⟨fun z => ⟨realise p (delay N z), ok z⟩,
      ((continuous_realise p).comp (continuous_delay N)).subtype_mk _⟩
  refine ⟨f, restore p δ N, fun z => ?_⟩
  funext n
  change (classify p).symm (classify p (delay N z)) (n+N) = z n
  rw [Homeomorph.symm_apply_apply, delay, ite_eq_right (by omega), Nat.add_sub_cancel]

end
end DeepThought.ScatterResolution
