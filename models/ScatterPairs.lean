import ScatterTolerance
import Mathlib.Analysis.Complex.Circle

/-! The paired sensor reads the sum of two cell energies at each index.
The visible history already fixes both centred cells, so this fixes the
radius of a pair of real means and leaves the angle undetermined. -/
namespace DeepThought.ScatterPairs
open ScatterGate ScatterLine ScatterCube ScatterSplit ScatterTolerance
open ScatterShell (Pair mass)
noncomputable section

abbrev Torus := ℕ → Circle

def loadAt (s : State Bool) (n : ℕ) : ℝ :=
  ScatterGate.sq (s.2.1 n) + ScatterGate.sq (s.2.2 n)

def mode (a : Pair) (n : ℕ) : ℂ := (a.1 n : ℂ) + (a.2 n : ℂ) * Complex.I

theorem mode_re (a : Pair) (n : ℕ) : (mode a n).re = a.1 n := by simp [mode]

theorem mode_im (a : Pair) (n : ℕ) : (mode a n).im = a.2 n := by simp [mode]

theorem mode_sq (a : Pair) (n : ℕ) :
    ‖mode a n‖^2 = (a.1 n)^2 + (a.2 n)^2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, mode_re, mode_im, pow_two, pow_two]

theorem continuous_mode (n : ℕ) : Continuous (fun a => mode a n) := by
  unfold mode
  fun_prop

theorem offset {s : State Bool} {p : Cube} (h : Same s (seed p)) (n : ℕ) :
    loadAt s n - (1/4 : ℝ)^n = 2 * (‖mode (extract s) n‖^2 - (μ p n)^2) := by
  obtain ⟨_, f, g⟩ := (ScatterFibre.both_iff _ _).mp h
  have i : err (s.2.1 n) = err (tape p n) := f n
  have o : err (s.2.2 n) = 0 := by
    rw [g n]
    funext j
    simp [seed, err, avg]
  rw [loadAt, ← cell p n, split_sq (s.2.1 n), split_sq (s.2.2 n),
    split_sq (tape p n), i, o, mode_sq]
  have h0 : ScatterGate.sq (0 : Vec Bool) = 0 := by simp [ScatterGate.sq]
  rw [h0]
  norm_num [extract, means, μ]
  ring

def spin (p : Cube) (z : Torus) : Pair :=
  (fun n => μ p n * (z n : ℂ).re, fun n => μ p n * (z n : ℂ).im)

theorem continuous_spin (p : Cube) : Continuous (spin p) := by
  have c (n : ℕ) : Continuous (fun z : Torus => (z n : ℂ)) :=
    (show Continuous (fun w : Circle => (w : ℂ)) from continuous_subtype_val).comp
      (continuous_apply n)
  exact Continuous.prodMk (continuous_pi fun n => continuous_const.mul (Complex.continuous_re.comp (c n)))
    (continuous_pi fun n => continuous_const.mul (Complex.continuous_im.comp (c n)))

theorem spin_mode (p : Cube) (z : Torus) (n : ℕ) :
    mode (spin p z) n = (μ p n : ℂ) * (z n : ℂ) := by
  apply Complex.ext <;> simp [mode_re, mode_im, spin]

theorem radius (p : Cube) (z : Torus) (n : ℕ) : ‖mode (spin p z) n‖ = μ p n := by
  rw [spin_mode, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (show 0 < μ p n from ScatterJoint.positive p n)]

theorem spin_mem (p : Cube) (z : Torus) : spin p z ∈ ScatterShell.shell (mass (μ p)) := by
  have hs : HasSum (fun n => ((spin p z).1 n)^2 + ((spin p z).2 n)^2) (mass (μ p)) := by
    simp only [← mode_sq, radius]
    exact Summable.hasSum (means_finite (budget p).1.1)
  have l : ScatterShell.Finite (spin p z).1 :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
      (fun _ => le_add_of_nonneg_right (sq_nonneg _)) hs.summable
  have r : ScatterShell.Finite (spin p z).2 :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
      (fun _ => le_add_of_nonneg_left (sq_nonneg _)) hs.summable
  exact ⟨l, r, (Summable.tsum_add l r).symm.trans hs.tsum_eq⟩

end
end DeepThought.ScatterPairs
