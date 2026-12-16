import TorusTwist
import Mathlib.Tactic.FieldSimp

/-! The time-one map is exactly the torus seam. Real times interpolate it
at a fixed *lifted* transverse location y. A sensor can control the starting
phase z. At integer times on a fixed spatial grid even full phase readings
leave an unbounded ambiguity in the winding number. -/
namespace DeepThought.TwistRecord
open Real TorusTwist
open scoped ContDiff
noncomputable section

def flow (n : ℤ) (y t : ℝ) : Equiv.Perm Circle :=
  Equiv.mulLeft (Circle.exp (2 * π * n * t * y))

theorem flow_formula (n : ℤ) (y t : ℝ) (z : Circle) :
    flow n y t z = Circle.exp (2 * π * n * t * y) * z := rfl

theorem smooth (n : ℤ) (z : Circle) :
    ContDiff ℝ ∞ (fun a : ℝ × ℝ => (flow n a.1 a.2 z : ℂ)) := by
  simp only [flow_formula, Circle.coe_mul, Circle.coe_exp]
  apply ContDiff.mul _ contDiff_const
  apply ContDiff.cexp
  apply ContDiff.mul _ contDiff_const
  exact Complex.ofRealCLM.contDiff.comp (by fun_prop : ContDiff ℝ ∞
    (fun a : ℝ × ℝ => 2 * π * (n : ℝ) * a.2 * a.1))

theorem compose (n : ℤ) (y t u : ℝ) (z : Circle) :
    flow n y (t+u) z = flow n y t (flow n y u z) := by
  simp only [flow_formula, ← mul_assoc, ← Circle.exp_add]
  congr 2
  ring

theorem reverse (n : ℤ) (y t : ℝ) (z : Circle) :
    flow n y (-t) (flow n y t z) = z := by
  rw [← compose]
  simp [flow_formula]

theorem no_collision (n : ℤ) (y t : ℝ) {z w : Circle} :
    flow n y t z = flow n y t w ↔ z = w := (flow n y t).injective.eq_iff

theorem integer_return (n p : ℤ) (y : ℝ) (z : Circle) :
    flow n y p z = seam n p y * z := rfl

def bit (z : Circle) : Bool := decide (0 ≤ (z : ℂ).re)

theorem opposite : bit 1 = true ∧ bit (Circle.exp π) = false := by
  simp [bit, Circle.coe_exp, Complex.exp_pi_mul_I]

/-- The observer gets every grid location, every signed integer time,
and every initial phase. This grants more data than a binary record. -/
def SameGrid (q n m : ℤ) : Prop :=
  ∀ a t : ℤ, flow n ((a : ℝ) / q) t = flow m ((a : ℝ) / q) t

theorem grid_iff {q : ℤ} (hq : 0 < q) (n m : ℤ) :
    SameGrid q n m ↔ q ∣ n - m := by
  have h : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  constructor
  · intro eq
    have e := congrArg (fun f : Equiv.Perm Circle => f 1) (eq 1 1)
    simp only [flow_formula, mul_one, Int.cast_one, Circle.exp_eq_exp] at e
    obtain ⟨k, hk⟩ := e
    refine ⟨k, Int.cast_injective (α := ℝ) ?_⟩
    push_cast
    field_simp at hk
    linarith
  · rintro ⟨k, hk⟩ a t
    have eq : (n : ℝ) = (m : ℝ) + q * k := by
      exact_mod_cast (show n = m + q*k by omega)
    apply Equiv.ext
    intro z
    rw [flow_formula, flow_formula]
    apply congrArg (fun v : Circle => v * z)
    rw [Circle.exp_eq_exp]
    refine ⟨k*t*a, ?_⟩
    push_cast
    rw [eq]
    field_simp

/-- A local change of phase coordinates can turn seam n into seam m exactly
when their difference has a global phase. -/
def Relabel (n m : ℤ) := Global (n-m)

theorem relabel_iff (n m : ℤ) : Relabel n m ↔ n = m := by
  rw [Relabel, global_iff, sub_eq_zero]

/-- No finite grid places a ceiling on the winding compatible with any
one return record, even with arbitrarily many returns. -/
theorem unbounded {q : ℤ} (hq : 0 < q) (n bound : ℤ) :
    ∃ m, bound < m ∧ SameGrid q n m ∧ ¬ Relabel n m := by
  let k := max (bound - n) 0 + 1
  have pos : 0 < k := by unfold k; omega
  have large : k ≤ q*k := by
    simpa using mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ q by omega) pos.le
  refine ⟨n + q*k, by unfold k at *; omega, (grid_iff hq _ _).mpr ⟨-k, by ring⟩, ?_⟩
  rw [relabel_iff]
  omega

/-- In the same initial phase and location, a fractional-time probe can
distinguish any two distinct integers. No thermal cost is assigned here. -/
theorem separating_time {m n : ℤ} (hlt : n < m) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∃ z, bit (flow n 1 t z) = true ∧ bit (flow m 1 t z) = false := by
  have h : (1 : ℝ) ≤ m - (n : ℝ) := by exact_mod_cast (show 1 ≤ m - n by omega)
  let t : ℝ := 1 / (2 * ((m : ℝ) - n))
  have pos : 0 < 2 * ((m : ℝ) - n) := by linarith
  refine ⟨t, one_div_pos.mpr pos, (div_lt_iff₀ pos).mpr (by linarith),
    flow n 1 (-t) 1, ?_, ?_⟩
  · rw [← compose, add_neg_cancel]
    simpa [flow_formula] using opposite.1
  · rw [flow_formula, flow_formula, mul_one, mul_one, mul_one, ← Circle.exp_add]
    have eq : 2*π*(m:ℝ)*t + 2*π*(n:ℝ)*(-t) = π := by
      have hn : (m:ℝ) - n ≠ 0 := by linarith
      unfold t
      field_simp
      ring
    rw [eq]
    exact opposite.2

end
end DeepThought.TwistRecord
