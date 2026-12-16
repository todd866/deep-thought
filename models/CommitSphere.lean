import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! A spatial pointer can copy a phase continuously from a common
blank. Each rotation is reversible and preserves squared length. -/
namespace DeepThought.CommitSphere
noncomputable section
open Real

abbrev Pointer := ℂ × ℝ
def lengthSq (v : Pointer) : ℝ := ‖v.1‖^2 + v.2^2
def north : Pointer := (0,1)
def frame (z : Circle) (v : Pointer) : Pointer := ((z : ℂ) * v.1, v.2)

def tilt (t : ℝ) (v : Pointer) : Pointer :=
  (⟨cos t * v.1.re + sin t * v.2, v.1.im⟩, cos t * v.2 - sin t * v.1.re)

def write (t : ℝ) (z : Circle) (v : Pointer) : Pointer :=
  frame z (tilt t (frame z⁻¹ v))

theorem frame_undo (z : Circle) (v : Pointer) : frame z⁻¹ (frame z v) = v := by
  simp [frame]

theorem tilt_undo (t : ℝ) (v : Pointer) : tilt (-t) (tilt t v) = v := by
  have unit := sin_sq_add_cos_sq t
  refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [tilt]
  · linear_combination v.1.re * unit
  · linear_combination v.2 * unit

theorem undo (t : ℝ) (z : Circle) (v : Pointer) : write (-t) z (write t z v) = v := by
  rw [write, write, frame_undo, tilt_undo]
  simpa using frame_undo z⁻¹ v

theorem continuous_write {X : Type*} [TopologicalSpace X] {t : X → ℝ} {z : X → Circle}
    {v : X → Pointer} (ht : Continuous t) (hz : Continuous z) (hv : Continuous v) :
    Continuous (fun a => write (t a) (z a) (v a)) := by
  have mk (x y : ℝ) : (⟨x,y⟩ : ℂ) = (x : ℂ) + (y : ℂ) * Complex.I :=
    (Complex.re_add_im ⟨x,y⟩).symm
  simp only [write, frame, tilt, mk]
  fun_prop

theorem at_time (t : ℝ) : Continuous (fun p : Circle × Pointer => (p.1, write t p.1 p.2)) := by
  exact continuous_fst.prodMk (continuous_write continuous_const continuous_fst continuous_snd)

def gate (t : ℝ) : (Circle × Pointer) ≃ₜ (Circle × Pointer) where
  toFun p := (p.1, write t p.1 p.2)
  invFun p := (p.1, write (-t) p.1 p.2)
  left_inv p := by simp [undo]
  right_inv p := by simp [show write t p.1 (write (-t) p.1 p.2) = p.2 by
    simpa using undo (-t) p.1 p.2]
  continuous_toFun := at_time t
  continuous_invFun := at_time (-t)

theorem frame_length (z : Circle) (v : Pointer) : lengthSq (frame z v) = lengthSq v := by
  simp [lengthSq, frame]

theorem tilt_length (t : ℝ) (v : Pointer) : lengthSq (tilt t v) = lengthSq v := by
  simp only [lengthSq, tilt, Complex.sq_norm, Complex.normSq_apply]
  linear_combination (v.1.re^2 + v.2^2) * sin_sq_add_cos_sq t

theorem fixed_length (t : ℝ) (z : Circle) (v : Pointer) :
    lengthSq (write t z v) = lengthSq v := by
  rw [write, frame_length, tilt_length, frame_length]

theorem start (z : Circle) (v : Pointer) : write 0 z v = v := by
  have zero (u : Pointer) : tilt 0 u = u := by ext <;> simp [tilt]
  rw [write, zero]
  simpa using frame_undo z⁻¹ v

theorem path (t : ℝ) (z : Circle) :
    write t z north = ((sin t : ℂ) * (z : ℂ),cos t) := by
  have eq : (⟨sin t,0⟩ : ℂ) = (sin t : ℂ) := rfl
  simp [write, north, frame, tilt, eq, mul_comm]

theorem copy (z : Circle) : write (π / 2) z north = ((z : ℂ),0) := by
  simp [path]

end
end DeepThought.CommitSphere
