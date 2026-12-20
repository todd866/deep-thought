import PhaseSilent

namespace DeepThought.PhaseProbe
open DeepThought.PhaseBranch DeepThought.PhaseSilent DeepThought.PhaseDriver
open DeepThought.PhaseOrbitLaw DeepThought.PhaseWordFlow DeepThought.PhaseFuture
open DeepThought.PhasePath DeepThought.PhaseDensity
noncomputable section

def challenge (u : ℝ) : Equiv.Perm State where
  toFun p := update (p.1-u,p.2)
  invFun p := ((update.symm p).1+u,(update.symm p).2)
  left_inv p := by simp
  right_inv p := by simp

def line (w : Word) : Line := Classical.choose (existsLine w)
def seed (w : Word) : State := frame (line w) 0
def sample (p : State) (n : ℤ) := (update ^ (3*n)) p

theorem good (w : Word) : valid w (line w) := Classical.choose_spec (existsLine w)

theorem passive (q : ℕ) (w : Word) : run q (seed w) = motion q repeated := by
  rw [run,seed,hidden (good w)]

theorem response (w : Word) (n : ℤ) (u : ℝ) :
    (challenge u (sample (seed w) n)).2 = right (line w) n + u := by
  rw [sample,seed,blocks (good w)]
  have e := congrArg Prod.snd (first (good w) n)
  change kick (line w n) - left (line w) n = right (line w) n at e
  change kick (line w n) - (left (line w) n - u) = _
  linarith

theorem active (w : Word) (n : ℤ) (u : ℝ) (hu : |u - 21/20| ≤ 1/500) :
    bit (challenge u (sample (seed w) n)).2 = w n := by
  rw [response,right,side]
  have a := (good w (n+1)).1
  unfold safe at a
  obtain ⟨b,c⟩ := abs_le.mp hu
  cases e : w n
  · have h := (fast (good w) n).2 e
    simp only [bit,decide_eq_false_iff_not]
    linarith
  · have h := (fast (good w) n).1 e
    simp only [bit,decide_eq_true_eq]
    linarith

theorem injective : Function.Injective seed := by
  intro w v e
  funext n
  have h := active w n (21/20) (by norm_num)
  rw [e,active v n (21/20) (by norm_num)] at h
  exact h.symm

theorem topology (q : ℕ) (w : Word) (n : ℤ) (u : ℝ) (hu : |u - 21/20| ≤ 1/500) :
    hasHole (inside (run q (challenge u (sample (seed w) n)) (1/2)) (3/4)) (q+1) ↔
      w n = false := by
  have h := observe q (challenge u (sample (seed w) n)) 0
  simpa only [Int.cast_zero,zero_add,zpow_zero,Equiv.Perm.one_apply,active w n u hu] using h

theorem restore (p : State) (u : ℝ) (n : ℤ) :
    (update ^ (3:ℤ)) ((challenge u).symm (challenge u (sample p n))) = sample p (n+1) := by
  rw [Equiv.symm_apply_apply,sample,sample,show 3*(n+1) = 3+3*n by ring,zpow_add,
    Equiv.Perm.mul_apply]

theorem uniqueLine {w : Word} {a b : Line} (ha : valid w a) (hb : valid w b) : a = b := by
  have bound (k : ℕ) (n : ℤ) : |a n-b n| ≤ (1/16:ℝ)^k := by
    induction k generalizing n with
    | zero =>
      have u := (ha n).1
      have v := (hb n).1
      unfold safe at *
      rw [abs_le,pow_zero]
      constructor <;> linarith
    | succ k ih =>
      have u := abs_le.mp (ih (n-1))
      have v := abs_le.mp (ih (n+1))
      rw [abs_le,(ha n).2,(hb n).2,pow_succ]
      unfold rule
      split <;> constructor <;> linarith [show 0 < (1/16:ℝ)^k by positivity]
  funext n
  by_contra ne
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (abs_pos.mpr (sub_ne_zero.mpr ne))
    (by norm_num : (1/16:ℝ) < 1)
  exact (not_lt.mpr (bound k n)) hk

theorem hiddenShift (w : Word) : (update ^ (3:ℤ)) (seed w) = seed (shift w) := by
  have v : valid (shift w) (fun n => line w (n+1)) := by
    intro n
    change safe (line w (n+1)) ∧ line w (n+1) =
      rule (w (n+1)) (line w (n-1+1)) (line w (n+1+1))
    rw [show n-1+1 = n+1-1 by omega]
    exact good w (n+1)
  have e := uniqueLine (good (shift w)) v
  have t := blocks (good w) 1
  rw [mul_one] at t
  rw [seed,seed,t,e]
  simp [frame,left]

end
end DeepThought.PhaseProbe
