import SquareLocal
import Mathlib.Tactic.Abel

/-! Reading direction for a sliding additive recurrence. No finiteness or
probability assumptions on the alphabet are needed for the cutoff. -/
namespace DeepThought.SquareHorizon
variable {G : Type*} [AddCommGroup G] {k m : ℕ} {x : ℕ → G}

def twice (a : G) := a+a

theorem reverse_step (a middle b : G) (h : b = a+middle) :
    a = b+middle ↔ twice a = twice b := by
  subst b
  unfold twice
  rw [show a+middle+(a+middle) = a+(a+middle+middle) by abel]
  exact (add_left_cancel_iff).symm

theorem slide (a b c middle : G) (u : b = a+middle) (v : c = b+middle) :
    twice c = twice b + (twice b - twice a) := by
  rw [v,u]
  unfold twice
  abel

def Moves (k : ℕ) (x : ℕ → G) : Prop :=
  ∀ i, twice (x (i+k+1)) = twice (x (i+k)) + (twice (x (i+k)) - twice (x i))

def Both (k m : ℕ) (x : ℕ → G) : Prop :=
  ∀ i, i < m → twice (x i) = twice (x (i+k))

theorem flat (law : Moves k x) (h : Both k m x) (i : ℕ) (hi : i ≤ m) :
    twice (x (i+k)) = twice (x k) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [show i+1+k = i+k+1 by omega,law i, h i (by omega),sub_self,add_zero]
    exact ih (by omega)

theorem criterion (law : Moves k x) :
    Both k m x ↔ ∀ i, i < m → twice (x i) = twice (x k) := by
  constructor
  · intro h i hi
    exact (h i hi).trans (flat law h i hi.le)
  · intro h i hi
    have e : ∀ j, j ≤ m → twice (x (j+k)) = twice (x k) := by
      intro j hj
      induction j with
      | zero => simp
      | succ j ih =>
        rw [show j+1+k = j+k+1 by omega,law j,ih (by omega),h j (by omega),sub_self,add_zero]
    exact (h i hi).trans (e i hi.le).symm

theorem forever (law : Moves k x) (h : Both k k x) :
    ∀ i, twice (x i) = twice (x k) := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rcases lt_trichotomy i k with hi | hi | hi
    · exact (criterion law).mp h i hi
    · rw [hi]
    · obtain ⟨j,hj⟩ : ∃ j, i = j+k+1 := ⟨i-k-1,by omega⟩
      rw [hj,law j,ih (j+k) (by omega),ih j (by omega),sub_self,add_zero]

theorem cutoff (law : Moves k x) (enough : k ≤ m) :
    Both k m x ↔ Both k k x := by
  constructor
  · exact fun h i hi => h i (hi.trans_le enough)
  · exact fun h => (criterion law).mpr fun i _ => forever law h i

end DeepThought.SquareHorizon
