import ArrayLine
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.Monoid.Unbundled.Pow

/-! A shear of the three-dot shift. At dyadic times an observer can see
an exact local return while the full array visits infinitely many states. -/
namespace DeepThought.ArrayDyadic
open ArrayIntegral ArrayLine
noncomputable section

variable {w : Tapes}

/-- Squaring a binary difference doubles its spacing. -/
theorem scale (h : Legal w) (m : ℕ) (j t : ℤ) :
    w (j + 2^m) (t + 2 * 2^m) = (w j t ^^ w j (t + 2^m)) := by
  induction m generalizing j t with
  | zero =>
    have e := congrFun (h j) (t+2)
    simpa only [pow_zero, mul_one, diff, add_sub_cancel_right,
      show t+2-1 = t+1 by omega] using e.symm
  | succ m ih =>
    let k : ℤ := 2^m
    rw [pow_succ, mul_two]
    change w (j + (k+k)) (t + 2*(k+k)) = (w j t ^^ w j (t + (k+k)))
    rw [show j + (k+k) = j+k+k by omega, show t + 2*(k+k) = t+2*k+2*k by omega,
      ih (j+k) (t+2*k)]
    rw [show t+2*k+k = t+k+2*k by omega, ih j t, ih j (t+k)]
    simp [k, add_assoc]

def Silent (w : Tapes) := ∀ t, w 0 t = false

theorem downstream (h : Legal w) (zero : Silent w) {j : ℤ} (hj : 0 ≤ j) (t : ℤ) :
    w j t = false := by
  lift j to ℕ using hj
  induction j generalizing t with
  | zero => exact zero _
  | succ j ih =>
    rw [Int.natCast_succ, ← h]
    simp [diff,ih]

theorem repeats (h : Legal w) (zero : Silent w) (m : ℕ) (j t : ℤ) (reach : 0 ≤ j + 2^m) :
    w j (t + 2^m) = w j t := by
  have e := scale h m j t
  rw [downstream h zero reach] at e
  symm
  simpa using e

theorem marker (h : Legal w) (zero : Silent w) (start : w (-1) 0 = true) (t : ℤ) :
    w (-1) t = true := by
  have one (s : ℤ) : w (-1) (s+1) = w (-1) s := repeats h zero 0 _ s (by decide)
  induction t with
  | zero => exact start
  | succ k ih => rw [one,ih]
  | pred k ih =>
    have e := one (-(k:ℤ)-1)
    rw [sub_add_cancel] at e
    exact e.symm.trans ih

theorem changes (h : Legal w) (zero : Silent w) (start : w (-1) 0 = true) (m : ℕ) :
    w (-(2^m)-1) (2^m) ≠ w (-(2^m)-1) 0 := by
  have e := scale h m (-(2^m)-1) 0
  rw [show -(2:ℤ)^m-1+2^m = -1 by omega, marker h zero start, zero_add] at e
  intro eq
  simp [eq] at e

theorem distinct {x : Space} (zero : Silent (history x)) (start : history x (-1) 0 = true) :
    Function.Injective (fun m : ℕ => run x (2^m)) := by
  have diff (m n : ℕ) (lt : m < n) : run x (2^m) ≠ run x (2^n) := by
    have less : (2:ℤ)^m < 2^n := pow_lt_pow_right₀ (by decide) lt
    intro eq
    apply changes (valid x) zero start m
    have e := repeats (valid x) zero n (-(2^m)-1) 0 (by omega)
    rw [zero_add] at e
    exact (congrArg (fun z : Space => (z (-(2^m)-1)).2) eq).trans e
  intro m n eq
  rcases lt_trichotomy m n with lt | same | gt
  · exact False.elim (diff m n lt eq)
  · exact same
  · exact False.elim (diff n m gt eq.symm)

end
end DeepThought.ArrayDyadic
