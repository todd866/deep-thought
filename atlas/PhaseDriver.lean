import PhaseOrbitLaw

namespace DeepThought.PhaseDriver
open DeepThought.PhaseOrbitLaw DeepThought.PhaseWordFlow
noncomputable section
abbrev State := ℝ × ℝ

def update : Equiv.Perm State where
  toFun p := (p.2,kick p.2 - p.1)
  invFun p := (kick p.1 - p.2,p.1)
  left_inv p := by simp
  right_inv p := by simp

theorem reverse (p : State) : Prod.swap (update (Prod.swap p)) = update.symm p := rfl

theorem regular : Continuous update ∧ Continuous update.symm := by
  change Continuous (fun p : State => (p.2,kick p.2 - p.1)) ∧
    Continuous (fun p : State => (kick p.1 - p.2,p.1))
  unfold kick clip
  constructor <;> fun_prop

def state (w : Word) (n : ℤ) : State := (position w (n-1),position w n)
def trace (p : State) : Word := fun n => bit (((update ^ n) p).2)

theorem nextState (w : Word) (n : ℤ) : update (state w n) = state w (n+1) := by
  change (position w n,kick (position w n) - position w (n-1)) = _
  rw [← recurrence]
  simp [state]

theorem iterate (w : Word) (n : ℤ) : (update ^ n) (state w 0) = state w n := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [add_comm,zpow_add,zpow_one,Equiv.Perm.mul_apply,ih,nextState,add_comm]
  | pred k ih =>
    rw [sub_eq_add_neg,add_comm,zpow_add,zpow_neg,zpow_one,Equiv.Perm.mul_apply,ih]
    apply update.injective
    rw [show ∀ p : State, update (update⁻¹ p) = p from update.apply_symm_apply,nextState]
    simp

theorem recover (w : Word) : trace (state w 0) = w := by
  funext n
  rw [trace,iterate]
  exact (saturated w n).2

theorem advance (p : State) : trace (update p) = shift (trace p) := by
  funext n
  change bit (((update ^ n) (update p)).2) = bit (((update ^ (n+1)) p).2)
  rw [zpow_add,zpow_one,Equiv.Perm.mul_apply]

theorem stableRead (w : Word) (n : ℤ) (z : ℝ)
    (h : |z - ((update ^ n) (state w 0)).2| < 1/3) : bit z = w n := by
  rw [iterate] at h
  change |z - position w n| < 1/3 at h
  have a := abs_le.mp (margin w n)
  obtain ⟨b,c⟩ := abs_lt.mp h
  cases e : w n <;> simp [e,digit] at a <;> simp [bit] <;> linarith

theorem unique (w : Word) (x : ℤ → ℝ) (B : ℝ) (b : ∀ n, |x n| ≤ B)
    (code : ∀ n, clip (x n) = digit (w n))
    (law : ∀ n, x (n+1) = kick (x n) - x (n-1)) :
    x = position w := by
  let D := fun n => x n - position w n
  have h (n : ℤ) : 17 * D n = 4 * (D (n+1) + D (n-1)) := by
    have f := law n
    have g := recurrence w n
    rw [kick,code] at f
    rw [kick,(saturated w n).1] at g
    unfold D
    linarith
  have estimate (k : ℕ) (n : ℤ) : |D n| ≤ (1/2:ℝ)^k * (B+5/3) := by
    induction k generalizing n with
    | zero =>
      rw [pow_zero,one_mul]
      exact (abs_sub _ _).trans (add_le_add (b n) (bounded w n))
    | succ k ih =>
      rw [pow_succ,abs_le]
      have a := abs_le.mp (ih (n+1))
      have c := abs_le.mp (ih (n-1))
      constructor <;> linarith [h n]
  funext n
  by_contra ne
  have p : 0 < |D n| := abs_pos.mpr (sub_ne_zero.mpr ne)
  have t : 0 < B+5/3 := by linarith [abs_nonneg (x n),b n]
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (div_pos p t) (by norm_num : (1/2:ℝ) < 1)
  exact (not_lt.mpr (estimate k n)) ((lt_div_iff₀ t).mp hk)

end
end DeepThought.PhaseDriver
