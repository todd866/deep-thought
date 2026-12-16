import CycleBlock
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Each coordinate rotates at a constant rate in turns per unit time.
Only the closing edge changes sign. Whether the two returns agree depends
on the time and the first input coordinate, irrespective of the cycle size. -/
namespace DeepThought.CycleDrive
open Real CycleBlock
open scoped ContDiff
noncomputable section
variable {p : ℕ}

def drive (b : Bool) (y : Fin (p+1) → ℝ) (t : ℝ) : Equiv.Perm (Fin (p+1) → Circle) :=
  Equiv.mulLeft (fun i => Circle.exp (2 * π * t * rate p b y i))

theorem drive_formula (b : Bool) (y : Fin (p+1) → ℝ) (t : ℝ) (z : Fin (p+1) → Circle)
    (i : Fin (p+1)) :
    drive b y t z i = Circle.exp (2 * π * t * rate p b y i) * z i := rfl

/-- Smooth in the entire input vector and time for every initial phase vector. -/
theorem smooth (b : Bool) (z : Fin (p+1) → Circle) :
    ContDiff ℝ ∞ (fun a : (Fin (p+1) → ℝ) × ℝ => fun i => (drive b a.1 a.2 z i : ℂ)) := by
  apply contDiff_pi.mpr
  intro i
  simp only [drive_formula, Circle.coe_mul, Circle.coe_exp]
  apply ContDiff.mul _ contDiff_const
  apply ContDiff.cexp
  apply ContDiff.mul _ contDiff_const
  refine Complex.ofRealCLM.contDiff.comp (f := fun a : (Fin (p+1) → ℝ) × ℝ =>
    2 * π * a.2 * rate p b a.1 i) ?_
  cases i using Fin.lastCases <;> cases b <;> simp [rate] <;> fun_prop

theorem compose (b : Bool) (y : Fin (p+1) → ℝ) (t u : ℝ) (z : Fin (p+1) → Circle) :
    drive b y (t + u) z = drive b y t (drive b y u z) := by
  funext i
  simp only [drive_formula, ← mul_assoc, ← Circle.exp_add]
  congr 2
  ring

theorem reverse (b : Bool) (y : Fin (p+1) → ℝ) (t : ℝ) (z : Fin (p+1) → Circle) :
    drive b y (-t) (drive b y t z) = z := by
  rw [← compose]
  funext i
  simp [drive_formula]

theorem no_collision (b : Bool) (y : Fin (p+1) → ℝ) (t : ℝ) {z w : Fin (p+1) → Circle} :
    drive b y t z = drive b y t w ↔ z = w := (drive b y t).injective.eq_iff

theorem speed (b : Bool) (y : Fin (p+1) → ℝ) (bound : ∀ i, |y i| ≤ 1) (i : Fin (p+1)) :
    |rate p b y i| ≤ 3 := by
  have est (x : ℝ) (hx : |x| ≤ 1) (j : Fin (p+1)) : |2 * y j - x| ≤ 3 := by
    have hy := abs_le.mp (bound j)
    have h := abs_le.mp hx
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  cases i using Fin.lastCases with
  | last =>
    simp only [rate, Fin.lastCases_last]
    apply est
    cases b <;> simpa using bound 0
  | cast j => simpa [rate] using est _ (bound j.succ) j.castSucc

/-- Exact coincidence criterion for the two sign choices. -/
theorem same_iff (y : Fin (p+1) → ℝ) (t : ℝ) :
    drive true y t = drive false y t ↔ ∃ k : ℤ, 2 * t * y 0 = k := by
  constructor
  · intro eq
    have h := congrArg (fun f : Equiv.Perm (Fin (p+1) → Circle) => f 1 (Fin.last p)) eq
    simp [drive_formula, rate, Circle.exp_eq_exp] at h
    obtain ⟨k, hk⟩ := h
    refine ⟨-k, ?_⟩
    push_cast
    apply mul_left_cancel₀ Real.pi_ne_zero
    linarith
  · rintro ⟨k, hk⟩
    apply Equiv.ext
    intro z
    funext i
    rw [drive_formula, drive_formula]
    apply congrArg (fun a : Circle => a * z i)
    cases i using Fin.lastCases with
    | cast j => simp [rate]
    | last =>
      rw [Circle.exp_eq_exp]
      refine ⟨-k, ?_⟩
      simp [rate, ← hk]
      ring

theorem half_grid (a : Fin (p+1) → ℤ) (t : ℤ) :
    drive true (fun i => (a i : ℝ) / 2) t = drive false (fun i => (a i : ℝ) / 2) t := by
  refine (same_iff _ _).mpr ⟨t * a 0, ?_⟩
  push_cast
  ring

/-- A quarter-turn in the first input separates the signs in one return. -/
theorem quarter (y : Fin (p+1) → ℝ) (hy : y 0 = 1 / 4) :
    drive true y 1 ≠ drive false y 1 := by
  intro eq
  obtain ⟨k, hk⟩ := (same_iff y 1).mp eq
  rw [hy] at hk
  have hlo : (0 : ℝ) < k := by linarith
  have hhi : (k : ℝ) < 1 := by linarith
  have : 0 < k := by exact_mod_cast hlo
  have : k < 1 := by exact_mod_cast hhi
  omega

end
end DeepThought.CycleDrive
