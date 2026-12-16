import ScatterLine
import ScatterLimit
import Mathlib.Tactic.FunProp

/-! Agreement in a finite assembly with a reversible infinite line.
Every fixed cell of the line tends to zero. Total squared distance between
full states is conserved, so this is convergence in the product topology. -/
namespace DeepThought.ScatterConsensus
open Filter Topology ScatterGate ScatterLine Function
noncomputable section

variable {ι : Type} [Fintype ι]

theorem decays {u : Line ι} (h : finiteLine u) : Tendsto u atTop (𝓝 0) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hs : Tendsto (fun n => ScatterGate.sq (u n)) atTop (𝓝 0) :=
    Summable.tendsto_atTop_zero h
  filter_upwards [hs.eventually (gt_mem_nhds (pow_pos he 2))] with n hn
  have ht : (u n i)^2 ≤ ScatterGate.sq (u n) :=
    Finset.single_le_sum (f := fun k => (u n k)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  rw [Pi.zero_apply, Real.dist_eq, sub_zero]
  nlinarith [sq_abs (u n i), abs_nonneg (u n i)]

theorem constant_avg [Nonempty ι] (m : ℝ) : avg (fun _ : ι => m) = m := by
  have h : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [avg, nsmul_eq_mul, h]

private lemma avg_zero : avg (0 : Vec ι) = 0 := by simp [avg]

private lemma err_cont (i : ι) : Continuous (fun u : Vec ι => err u i) := by
  unfold err avg
  fun_prop

variable [Nonempty ι]

theorem recurrence (s : State ι) (i : ι) (n : ℕ) :
    err (step^[n+1] s).1 i =
      (3/5 : ℝ) * err (step^[n] s).1 i + (4/5 : ℝ) * err (s.2.1 n) i := by
  rw [iterate_succ_apply', step, err_visible, head, zero_add]

/-- For agreement with the conserved average, vanishing *relative*
incoming signals are necessary and sufficient. Common drift is allowed. -/
theorem criterion (s : State ι) (i : ι) :
    Tendsto (fun n => err (step^[n] s).1 i) atTop (𝓝 0) ↔
      Tendsto (fun n => err (s.2.1 n) i) atTop (𝓝 0) :=
  ScatterLimit.relax_iff _ _ (recurrence s i)

theorem assembly {s : State ι} (h : finiteLine s.2.1) :
    Tendsto (fun n => (step^[n] s).1) atTop (𝓝 (fun _ : ι => avg s.1)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  have hu : Tendsto (fun n => err (s.2.1 n) i) atTop (𝓝 0) := by
    have h0 : err (0 : Vec ι) i = 0 := by simp [err, avg_zero]
    rw [← h0]
    exact ((err_cont i).tendsto _).comp (decays h)
  have hv := (criterion s i).mpr hu
  have lim := hv.add (tendsto_const_nhds (x := avg s.1))
  simpa only [err, mean, sub_add_cancel, zero_add] using lim

def settled (ι : Type) (m : ℝ) : State ι := (fun _ => m, 0, 0)

theorem fixed (m : ℝ) : step (settled ι m) = settled ι m := by
  have out : emitted (fun _ : ι => m) 0 = 0 := by
    funext i
    simp [emitted, err, constant_avg, avg_zero]
  have stay : visible (fun _ : ι => m) 0 = fun _ => m := by
    funext i
    simp [visible, err, constant_avg, avg_zero]
  have empty : push (0 : Vec ι) 0 = 0 := by funext n; cases n <;> rfl
  simp only [step, settled, Pi.zero_apply, out, stay, empty]
  rfl

private lemma emitted_limit {x u : ℕ → Vec ι} {m : ℝ}
    (hx : Tendsto x atTop (𝓝 (fun _ : ι => m))) (hu : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun n => emitted (x n) (u n)) atTop (𝓝 0) := by
  apply tendsto_pi_nhds.mpr
  intro i
  have ha : Continuous (avg (ι := ι)) := by unfold avg; fun_prop
  have h₁ := (ha.tendsto _).comp hu
  have h₂ := ((err_cont i).tendsto _).comp hx
  have h₃ := ((err_cont i).tendsto _).comp hu
  have h := (h₁.add (h₂.const_mul (4/5))).sub (h₃.const_mul (3/5))
  simpa only [comp_apply, emitted, err, constant_avg, avg_zero, Pi.zero_apply,
    sub_self, mul_zero, add_zero] using h

/-- Every cell at a fixed distance behind the junction eventually sees
a vanishing signal. This imposes no condition on the initial output line. -/
theorem past {s : State ι} (h : finiteLine s.2.1) (k : ℕ) :
    Tendsto (fun n => (step^[n] s).2.2 k) atTop (𝓝 0) := by
  induction k with
  | zero =>
    apply (tendsto_add_atTop_iff_nat 1).mp
    simp only [iterate_succ_apply', step, push, head, zero_add]
    exact emitted_limit (assembly h) (decays h)
  | succ k ih =>
    apply (tendsto_add_atTop_iff_nat 1).mp
    simp only [iterate_succ_apply', step, push]
    exact ih

theorem local_limit {s : State ι} (h : finiteLine s.2.1) :
    Tendsto (fun n => step^[n] s) atTop (𝓝 (settled ι (avg s.1))) := by
  have inc : Tendsto (fun n => (step^[n] s).2.1) atTop (𝓝 0) := by
    refine tendsto_pi_nhds.mpr fun k => ?_
    simp only [head, Nat.add_comm k, Pi.zero_apply]
    exact (tendsto_add_atTop_iff_nat k).mpr (decays h)
  have out : Tendsto (fun n => (step^[n] s).2.2) atTop (𝓝 0) :=
    tendsto_pi_nhds.mpr (past h)
  exact (assembly h).prodMk_nhds (inc.prodMk_nhds out)

/-- The mean is a complete invariant for continuous conserved readings
in the product topology. Energy is conserved but is not continuous in
this topology. Continuity at the limiting states alone suffices. -/
theorem factor {Y : Type} [TopologicalSpace Y] [T2Space Y]
    (read : State ι → Y) {s : State ι} (hc : ContinuousAt read (settled ι (avg s.1)))
    (inv : ∀ s, FiniteEnergy s → read (step s) = read s)
    (hs : FiniteEnergy s) :
    read s = read (settled ι (avg s.1)) := by
  have seen (n : ℕ) : read (step^[n] s) = read s := by
    clear hc
    induction n generalizing s with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply, ih (stays_finite hs), inv s hs]
  have eq : Tendsto (fun n => read (step^[n] s)) atTop (𝓝 (read s)) := by
    simp only [seen]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique eq (hc.tendsto.comp (local_limit hs.1))

end
end DeepThought.ScatterConsensus
