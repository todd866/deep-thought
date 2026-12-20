import PhaseBranch

namespace DeepThought.PhaseSilent
open DeepThought.PhaseBranch DeepThought.PhaseDriver DeepThought.PhaseOrbitLaw
open DeepThought.PhaseWordFlow
noncomputable section
variable {w : Word} {a : Line}

def side (x y : ℝ) := (68*x+16*y-315)/273
def left (a : Line) (n : ℤ) := side (a n) (a (n-1))
def right (a : Line) (n : ℤ) := side (a n) (a (n+1))
def frame (a : Line) (n : ℤ) : State := (left a n,a n)

theorem negative {x y : ℝ} (u : safe x) (v : safe y) :
    -11/10 < side x y ∧ side x y < -1 := by
  unfold safe at *
  unfold side
  constructor <;> linarith

theorem fast (h : valid w a) (n : ℤ) :
    (w n = true → 39/100 ≤ a n) ∧ (w n = false → a n ≤ 31/100) := by
  have e := ranges (h (n-1)).1 (h (n+1)).1
  rw [(h n).2]
  cases w n <;> simp
  · exact e.2.2
  · exact e.1.1

theorem first (h : valid w a) (n : ℤ) :
    update (frame a n) = (a n,right a n) := by
  change (a n,kick (a n)-left a n) = _
  have t := (h n).2
  have u := (h n).1.1
  have e := fast h n
  unfold kick clip left right side
  cases b : w n
  · have low := e.2 b
    rw [min_eq_right (by linarith),max_eq_right (by linarith)]
    simp [rule,b] at t
    congr 1
    linarith
  · have high := e.1 b
    rw [min_eq_left (by linarith),max_eq_right (by norm_num)]
    simp [rule,b] at t
    congr 1
    linarith

theorem between {x y : ℝ} (u : safe x) (v : safe y) :
    kick (side x y) = x + side y x := by
  have t := (negative u v).2
  rw [kick,clip,min_eq_right (by linarith),max_eq_left (by linarith)]
  unfold side
  ring

theorem second (h : valid w a) (n : ℤ) :
    update (update (frame a n)) = (right a n,left a (n+1)) := by
  rw [first h]
  change (right a n,kick (right a n)-a n) = _
  rw [right,between (h n).1 (h (n+1)).1,left,add_sub_cancel_right,add_sub_cancel_left]

theorem third (h : valid w a) (n : ℤ) :
    update (update (update (frame a n))) = frame a (n+1) := by
  rw [second h]
  change (left a (n+1),kick (left a (n+1))-right a n) = _
  simp only [frame,left,add_sub_cancel_right,right,between (h (n+1)).1 (h n).1,
    add_sub_cancel_right]

theorem blocks (h : valid w a) (n : ℤ) :
    (update ^ (3*n)) (frame a 0) = frame a n := by
  have t (i : ℤ) : (update ^ (3*(i+1))) (frame a 0) =
      update (update (update ((update ^ (3*i)) (frame a 0)))) := by
    rw [show 3*(i+1) = 1+(1+(1+3*i)) by ring]
    simp only [zpow_add,zpow_one,Equiv.Perm.mul_apply]
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih => rw [t,ih,third h]
  | pred k ih =>
    apply update.injective
    apply update.injective
    apply update.injective
    rw [← t,third h,sub_add_cancel,ih]

def repeated : Word := fun j => decide (j%3 = 0)

theorem hidden (h : valid w a) : trace (frame a 0) = repeated := by
  funext j
  let n := j/3
  have e : j = 3*n ∨ j = 1+3*n ∨ j = 1+(1+3*n) := by unfold n; omega
  rw [trace,repeated]
  rcases e with u|u|u
  · rw [u,blocks h]
    have p := (h n).1.1
    simp [frame,bit,show 0 < a n by linarith]
  · rw [u,zpow_add,zpow_one,Equiv.Perm.mul_apply,blocks h,first h]
    have b : right a n < -1 := (negative (h n).1 (h (n+1)).1).2
    simp [bit,show ¬ 0 < right a n by linarith]
  · rw [u,zpow_add,zpow_add,zpow_one,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,blocks h,second h]
    have b : left a (n+1) < -1 := (negative (h (n+1)).1 (h (n+1-1)).1).2
    simp [bit,show ¬ 0 < left a (n+1) by linarith,show (1+(1+3*n))%3 ≠ 0 by omega]

end
end DeepThought.PhaseSilent
