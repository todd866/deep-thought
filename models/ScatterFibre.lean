import ScatterHistory
import ScatterArrow

/-! The complete analogue record in both time directions determines
every centred cell, leaving the cell means free. Recording the squared
amplitudes as well fixes each mean up to sign. -/
namespace DeepThought.ScatterFibre
open Function ScatterGate ScatterLine ScatterHistory ScatterArrow
noncomputable section
variable {ι : Type} [Fintype ι] [Nonempty ι]

theorem forward_iff (s t : State ι) :
    (∀ n, (step^[n] s).1 = (step^[n] t).1) ↔
      s.1 = t.1 ∧ (∀ n, err (s.2.1 n) = err (t.2.1 n)) := by
  constructor
  · intro h
    refine ⟨h 0, fun n => ?_⟩
    rw [← forced s n, ← forced t n, funext h]
  · rintro ⟨init, cells⟩ n
    induction n with
    | zero => exact init
    | succ n ih =>
      rw [iterate_succ_apply', iterate_succ_apply', step, step, head, head, zero_add, ih]
      funext i
      change visible _ (s.2.1 n) i = visible _ (t.2.1 n) i
      rw [visible, visible, cells n]

theorem both_iff (s t : State ι) :
    ((∀ n, (step^[n] s).1 = (step^[n] t).1) ∧
     (∀ n, (undo^[n] s).1 = (undo^[n] t).1)) ↔
      s.1 = t.1 ∧ (∀ n, err (s.2.1 n) = err (t.2.1 n)) ∧
        (∀ n, err (s.2.2 n) = err (t.2.2 n)) := by
  simp only [backward, forward_iff]
  change (_ ∧ ∀ n, (step^[n] (reverse s)).1 = (step^[n] (reverse t)).1) ↔ _
  rw [forward_iff]
  simp only [reverse]
  tauto

theorem abs_mean {v w : Vec ι} (h : err v = err w)
    (e : ScatterGate.sq v = ScatterGate.sq w) : |avg v| = |avg w| := by
  rw [split_sq v, split_sq w, h, add_left_inj] at e
  have hc : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply (sq_eq_sq₀ (abs_nonneg _) (abs_nonneg _)).mp
  rw [sq_abs, sq_abs]
  exact mul_left_cancel₀ hc e

theorem two_choices {v w : Vec ι} (h : err v = err w)
    (e : ScatterGate.sq v = ScatterGate.sq w) :
    v = w ∨ v = (fun i => w i - 2 * avg w) := by
  rcases abs_eq_abs.mp (abs_mean h e) with same | opposite
  · left
    funext i
    have hh := congrFun h i
    unfold err at hh
    linarith
  · right
    funext i
    have hh := congrFun h i
    unfold err at hh
    linarith

end
end DeepThought.ScatterFibre
