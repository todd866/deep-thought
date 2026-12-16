import ArrayIntegral
import Mathlib.Logic.Equiv.Defs

/-! The same two-cell XOR rule on the integer line. Both time directions
are included. A legal array of traces is determined by its time-zero slice. -/
namespace DeepThought.ArrayLine
open ArrayIntegral
noncomputable section

abbrev Space := ℤ → Bool × Bool

def next (x : Space) (j : ℤ) := ((x j).2, (x (j-1)).1 ^^ (x (j-1)).2)
def prev (x : Space) (j : ℤ) := ((x (j+1)).2 ^^ (x j).1, (x j).1)

theorem undo (x : Space) : prev (next x) = x := by
  funext j
  simp [prev,next]

theorem redo (x : Space) : next (prev x) = x := by
  funext j
  simp [next,prev]

def run (x : Space) : ℤ → Space := walk x (fun _ => next) (fun _ => prev)

theorem now (x : Space) : run x 0 = x := start _ _ _

theorem tick (x : Space) (t : ℤ) : run x (t+1) = next (run x t) :=
  step x (fun _ => next) (fun _ => prev) (fun _ => redo) t

theorem untick (x : Space) (t : ℤ) : run x (t-1) = prev (run x t) := by
  have e := tick x (t-1)
  rw [sub_add_cancel] at e
  exact (undo _).symm.trans (congrArg prev e.symm)

def history (x : Space) : Tapes := fun j t => (run x t j).2

def slice (w : Tapes) (t : ℤ) : Space := fun j => (w j (t-1), w j t)

theorem recover (x : Space) (t : ℤ) : slice (history x) t = run x t := by
  funext j
  change ((run x (t-1) j).2, (run x t j).2) = run x t j
  rw [untick]
  rfl

theorem valid (x : Space) : Legal (history x) := by
  intro j
  funext t
  have e : run x t = next (slice (history x) (t-1)) := by
    rw [recover,← tick,sub_add_cancel]
  change (history x j (t-2) ^^ history x j (t-1)) = (run x t (j+1)).2
  rw [e]
  simp only [next,slice,add_sub_cancel_right,show t-1-1 = t-2 by omega]

theorem following {w : Tapes} (h : Legal w) (t : ℤ) : slice w (t+1) = next (slice w t) := by
  funext j
  have e := congrFun (h (j-1)) (t+1)
  simp only [diff,sub_add_cancel,add_sub_cancel_right,show t+1-2 = t-1 by omega] at e
  simp only [slice,next,add_sub_cancel_right,e]

theorem realise {w : Tapes} (h : Legal w) (t : ℤ) : run (slice w 0) t = slice w t := by
  induction t with
  | zero => exact now _
  | succ k ih => rw [tick,ih,following h]
  | pred k ih =>
    have e := following h (-(k:ℤ)-1)
    rw [sub_add_cancel] at e
    rw [untick,ih,e,undo]

theorem readback {w : Tapes} (h : Legal w) : history (slice w 0) = w := by
  funext j t
  unfold history
  rw [realise h]
  rfl

def split : Space ≃ Stream × Bits where
  toFun x := (history x 0, hidden (history x))
  invFun p := slice (build p.1 p.2) 0
  left_inv x := by
    have e := unique (legal (history x 0) (hidden (history x))) (valid x)
      (visible _ _) (secret _ _)
    change slice (build _ _) 0 = x
    rw [e,recover,now]
  right_inv p := by
    change (history (slice (build p.1 p.2) 0) 0,
      hidden (history (slice (build p.1 p.2) 0))) = p
    rw [readback (legal _ _),visible,secret]

end
end DeepThought.ArrayLine
