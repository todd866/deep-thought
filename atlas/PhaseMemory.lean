import PhaseODE
import GainTrace
noncomputable section
namespace DeepThought.PhaseMemory
open PhaseODE GainTrace

def gain (ω : ℝ) (n : ℕ) := (1 - Real.cos (plus ω n - minus ω n))/2

theorem identify (ω : ℝ) : gain ω = r := by
  funext n
  rw [gain,sample]
  ring

theorem unit (n : ℕ) : 0 ≤ r n ∧ r n ≤ 1 := by
  unfold r
  exact ⟨by positivity,(div_le_one (by positivity)).mpr (by linarith)⟩

theorem grows : Monotone r := by
  apply monotone_nat_of_le_succ
  intro n
  unfold r
  rw [pow_succ,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [show (0:ℝ) < 2^n by positivity]

theorem margin (n : ℕ) (h : 8 ≤ n) : 81/100 < 2*r n - r (n-1) := by
  rcases h.eq_or_lt with e|l
  · subst n; norm_num [r]
  have p := grows (show 9 ≤ n by omega)
  have q := grows (Nat.sub_le n 1)
  linarith [show 81/100 < r 9 by norm_num [r]]

theorem recover (ω : ℝ) (u v : List Bool) (len : u.length = v.length) (late : 11 ≤ u.length)
    (x y : ℝ) (a : Run (gain ω) u x y) (b : Run (gain ω) v x y) : u.take 3 = v.take 3 := by
  rw [identify] at a b
  exact GainTrace.recover r unit grows 8 margin u v len late x y a b

def path (e : ℝ) : List Bool → ℝ
  | [] => 0
  | b::w => (path e w + if b then 2*r w.length else 0)/3 + e

theorem realise (e : ℝ) (h : |e| ≤ 1/100) (w : List Bool) :
    Run r w (path e w) (-(path e w)) := by
  apply GainTrace.lift
  induction w with
  | nil => rfl
  | cons b w ih =>
    refine ⟨_,ih,?_⟩
    rw [path,abs_le]
    rw [abs_le] at h
    constructor <;> linarith

/-- Solve for equal final readings using constant opposing errors. -/
def error (n : ℕ) :=
  let u := false::false::false::List.replicate (n-3) true
  let v := false::false::true::List.replicate (n-3) false
  (path 0 v - path 0 u) / (3*(1-1/(3:ℝ)^n))

theorem before (ω : ℝ) (n : ℕ) (a : 3 ≤ n) (b : n ≤ 10) :
    ∃ u v : List Bool, ∃ x y, u.length = n ∧ v.length = n ∧ u.take 3 ≠ v.take 3 ∧
      Run (gain ω) u x y ∧ Run (gain ω) v x y := by
  rw [identify]
  let u := false::false::false::List.replicate (n-3) true
  let v := false::false::true::List.replicate (n-3) false
  have check : |error n| ≤ 1/100 ∧ path (error n) u = path (-(error n)) v := by
    unfold u v
    interval_cases n <;> norm_num [error,List.replicate_succ,path,r,abs_le]
  refine ⟨u,v,_,_,by simp [u]; omega,by simp [v]; omega,by simp [u,v],
    realise _ check.1 u,?_⟩
  rw [check.2]
  exact realise _ (by rw [abs_neg]; exact check.1) v

end DeepThought.PhaseMemory
