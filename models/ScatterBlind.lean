import ScatterCube
import ScatterFibre

/-! In a two-coordinate cell, (a,b) and (−b,−a) have identical
deviations and squared amplitude. Their means have opposite signs.
Each incoming cell can make this choice independently. -/
namespace DeepThought.ScatterBlind
open ScatterGate ScatterLine
noncomputable section

abbrev Cube := ScatterCube.Cube

def tape (p : Cube) (b : ℕ → Bool) : Line Bool := fun n i =>
  if b n then -ScatterCube.tape p n (!i) else ScatterCube.tape p n i

def seed (p : Cube) (b : ℕ → Bool) : State Bool := (ScatterCube.initial, tape p b, 0)

theorem original (p : Cube) : seed p (fun _ => false) = ScatterCube.seed p := rfl

/-- At the all-zero dial setting the pairs are scaled (0,1) or (−1,0). -/
theorem zero_pair (b : ℕ → Bool) (n : ℕ) :
    (tape 0 b n false, tape 0 b n true) =
      if b n then (-((1/2 : ℝ)^n), 0) else (0, (1/2 : ℝ)^n) := by
  have sqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]
  cases h : b n <;> norm_num [h, tape, ScatterCube.tape, ScatterArc.arc, sqrt4]

theorem centred (p : Cube) (b : ℕ → Bool) (n : ℕ) :
    err (tape p b n) = err (ScatterCube.tape p n) := by
  funext i
  cases h : b n <;> cases i <;> simp [err, avg, tape, h] <;> ring

theorem cell (p : Cube) (b : ℕ → Bool) (n : ℕ) :
    ScatterGate.sq (tape p b n) = (1/4 : ℝ)^n := by
  rw [← ScatterCube.cell p n]
  cases h : b n <;> simp [ScatterGate.sq, tape, h, add_comm]

theorem budget (p : Cube) (b : ℕ → Bool) :
    FiniteEnergy (seed p b) ∧ total (seed p b) = 178/3 := by
  simpa only [seed, ScatterCube.seed, FiniteEnergy, finiteLine, total, stored,
    cell, ScatterCube.cell] using ScatterCube.budget p

/-- Even both assembly coordinates at every integer time leave these
independent choices undetermined. -/
theorem history (p : Cube) (b : ℕ → Bool) :
    (∀ n, (step^[n] (seed p b)).1 = (step^[n] (ScatterCube.seed p)).1) ∧
    (∀ n, (undo^[n] (seed p b)).1 = (undo^[n] (ScatterCube.seed p)).1) :=
  (ScatterFibre.both_iff _ _).mpr ⟨rfl, centred p b, fun _ => rfl⟩

/-- For every fixed dial sequence, the independent signs form a closed
copy of Cantor space in the state space with its product topology. -/
theorem embedding (p : Cube) : Topology.IsClosedEmbedding (seed p) := by
  have ct : Continuous (tape p) := by
    refine continuous_pi fun n => continuous_pi fun i => ?_
    have h : Continuous (fun a : Bool =>
        if a then -ScatterCube.tape p n (!i) else ScatterCube.tape p n i) :=
      continuous_of_discreteTopology
    exact h.comp (continuous_apply n)
  have cs : Continuous (seed p) := continuous_const.prodMk (ct.prodMk continuous_const)
  apply cs.isClosedEmbedding
  intro b c eq
  funext n
  have e : tape p b n true = tape p c n true :=
    congrArg (fun s : State Bool => s.2.1 n true) eq
  have lo := (p n).property.1
  have hi := (p n).property.2
  have pos : 0 < 4 - (p n).val^2 := by nlinarith
  have right : 0 < ScatterCube.tape p n true := by
    simp only [ScatterCube.tape, ScatterArc.arc, ↓reduceIte]
    positivity
  have left : 0 ≤ ScatterCube.tape p n false := by
    simp only [ScatterCube.tape, ScatterArc.arc, Bool.false_eq_true, ↓reduceIte]
    positivity
  cases hb : b n <;> cases hc : c n <;> simp [tape, hb, hc] at e ⊢ <;> linarith

end
end DeepThought.ScatterBlind
