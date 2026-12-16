import ScatterGate
import ScatterReturn
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith

/-! A finite ring feeds the emitted vector back after a delay. The state
uses Euclidean distance over all real entries, including the assembly. -/
namespace DeepThought.ScatterRing
open ScatterGate Filter Topology
noncomputable section

/-- The assembly occupies none. The L other vectors are the return path. -/
abbrev State (ι : Type) (L : ℕ) := EuclideanSpace ℝ (Option (Fin L) × ι)

variable {ι : Type} {L : ℕ}

def assembly (x : State ι L) : Vec ι := fun i => x (none, i)

def cell (x : State ι L) (j : Fin L) : Vec ι := fun i => x (some j, i)

variable [Fintype ι]

/-- A ring of length L+1 has a head even when L is zero. Scatter there,
shift every other cell towards the head, then fill the last slot. -/
def step (x : State ι (L+1)) : State ι (L+1) :=
  WithLp.toLp 2 fun p => match p.1 with
    | none => visible (assembly x) (cell x 0) p.2
    | some j => Fin.lastCases (emitted (assembly x) (cell x 0) p.2)
        (fun k => cell x k.succ p.2) j

theorem step_assembly (x : State ι (L+1)) :
    assembly (step x) = visible (assembly x) (cell x 0) := rfl

theorem step_shift (x : State ι (L+1)) (j : Fin L) :
    cell (step x) j.castSucc = cell x j.succ := by
  funext i
  simp [cell, step]

theorem step_last (x : State ι (L+1)) :
    cell (step x) (Fin.last L) = emitted (assembly x) (cell x 0) := by
  funext i
  simp [cell, step]

private theorem dist_sq (x y : State ι L) :
    dist x y ^ 2 = ScatterGate.sq (assembly x - assembly y) +
      ∑ j, ScatterGate.sq (cell x j - cell y j) := by
  rw [EuclideanSpace.dist_sq_eq, Fintype.sum_prod_type, Fintype.sum_option]
  simp [ScatterGate.sq, assembly, cell, Real.dist_eq]

private theorem step_zero : step (0 : State ι (L+1)) = 0 := by
  ext ⟨j,i⟩
  cases j with
  | none => simp [step, visible, err, avg, assembly, cell]
  | some j =>
    cases j using Fin.lastCases <;> simp [step, emitted, err, avg, assembly, cell]

variable [Nonempty ι]

/-- The gate preserves the squared distance of the two affected vectors.
The shift merely relabels every remaining term in the sum. -/
theorem isometry : Isometry (step : State ι (L+1) → State ι (L+1)) := by
  apply Isometry.of_dist_eq
  intro x y
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [dist_sq, dist_sq, Fin.sum_univ_castSucc,
    Fin.sum_univ_succ (fun j => ScatterGate.sq (cell x j - cell y j))]
  simp only [step_shift, step_assembly, step_last]
  have h := ScatterGate.distance (assembly x, cell x 0) (assembly y, cell y 0)
  simp only [mix] at h
  linarith

private theorem captured (x : State ι (L+1)) (n : ℕ) :
    step^[n] x ∈ Metric.closedBall 0 (dist x 0) := by
  rw [Metric.mem_closedBall]
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have d := isometry.dist_eq (step^[n] x) 0
    rw [step_zero] at d
    exact d.le.trans ih

/-- Return of the full assembly and all cells simultaneously. -/
theorem recurrence (x : State ι (L+1)) :
    ∃ r : ℕ → ℕ, Tendsto r atTop atTop ∧ Tendsto (fun j => step^[r j] x) atTop (𝓝 x) :=
  ScatterReturn.return_times isometry (isCompact_closedBall 0 (dist x 0))
    (Frequently.of_forall (captured x))

/-- Every convergent continuous observation of the assembly is constant. -/
theorem signal_constant {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    (x : State ι (L+1)) {P : Vec ι → Y} (hP : Continuous P) {c : Y}
    (lim : Tendsto (fun n : ℕ => P (assembly (step^[n] x))) atTop (𝓝 c)) :
    ∀ n : ℕ, P (assembly (step^[n] x)) = c := by
  have h : Continuous (assembly : State ι (L+1) → Vec ι) :=
    continuous_pi fun i => PiLp.continuous_apply 2 (fun _ => ℝ) (none, i)
  exact ScatterReturn.observation_constant isometry (isCompact_closedBall 0 (dist x 0))
    (Frequently.of_forall (captured x)) (hP.comp h) lim

/-- A quiet first cell and a nonuniform assembly force a change at the
first step. Recirculation then precludes convergence to any vector. -/
theorem no_limit (x : State ι (L+1)) (quiet : ∀ i, err (cell x 0) i = 0)
    (different : ∃ i, err (assembly x) i ≠ 0) (v : Vec ι) :
    ¬ Tendsto (fun n : ℕ => assembly (step^[n] x)) atTop (𝓝 v) := by
  intro lim
  have h := signal_constant x continuous_id lim
  have first : visible (assembly x) (cell x 0) = assembly x := (h 1).trans (h 0).symm
  obtain ⟨i, hi⟩ := different
  have eq := err_visible (assembly x) (cell x 0) i
  rw [first, quiet] at eq
  exact hi (by linarith)

end
end DeepThought.ScatterRing
