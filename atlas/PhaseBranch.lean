import PhaseFuture

namespace DeepThought.PhaseBranch
open DeepThought.PhaseWordFlow Filter Topology
noncomputable section

abbrev Line := ℤ → ℝ
def rule (b : Bool) (x y : ℝ) :=
  if b then (1575+64*(x+y))/4097 else (630-16*(x+y))/2047

def safe (x : ℝ) := 29/100 ≤ x ∧ x ≤ 41/100
def valid (w : Word) (a : Line) :=
  ∀ n, safe (a n) ∧ a n = rule (w n) (a (n-1)) (a (n+1))

theorem ranges {x y : ℝ} (u : safe x) (v : safe y) :
    (39/100 ≤ rule true x y ∧ rule true x y ≤ 41/100) ∧
    (29/100 ≤ rule false x y ∧ rule false x y ≤ 31/100) := by
  unfold safe at *
  norm_num [rule]
  constructor <;> constructor <;> linarith

theorem stable (b : Bool) {x y : ℝ} (u : safe x) (v : safe y) : safe (rule b x y) := by
  have a := ranges u v
  cases b <;> unfold safe <;> constructor <;> linarith

def approx (w : Word) : ℕ → Line
  | 0 => fun _ => 1/3
  | k+1 => fun n => rule (w n) (approx w k (n-1)) (approx w k (n+1))

theorem box (w : Word) (k : ℕ) (n : ℤ) : safe (approx w k n) := by
  induction k generalizing n with
  | zero => norm_num [safe,approx]
  | succ k ih => exact stable _ (ih _) (ih _)

theorem geometric (w : Word) (k : ℕ) (n : ℤ) :
    dist (approx w k n) (approx w (k+1) n) ≤ 1 * (1/16:ℝ)^k := by
  induction k generalizing n with
  | zero =>
    have a := box w 0 n
    have b := box w 1 n
    unfold safe at *
    rw [Real.dist_eq,abs_le]
    constructor <;> linarith
  | succ k ih =>
    have a := ih (n-1)
    have b := ih (n+1)
    rw [Real.dist_eq,abs_le] at a b
    have e (j : ℕ) : approx w (j+1) n = rule (w n) (approx w j (n-1)) (approx w j (n+1)) := rfl
    rw [Real.dist_eq,abs_le,pow_succ,e k,e (k+1)]
    unfold rule
    split <;> constructor <;> linarith [show (0:ℝ) < (1/16:ℝ)^k by positivity]

set_option maxHeartbeats 800000 in
theorem existsLine (w : Word) : ∃ a : Line, valid w a := by
  have conv (n : ℤ) : ∃ x, Tendsto (fun k => approx w k n) atTop (𝓝 x) :=
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (1/16) 1
      (by norm_num) (fun k => geometric w k n))
  choose a ha using conv
  refine ⟨a,fun n => ⟨?_,?_⟩⟩
  · exact isClosed_Icc.mem_of_tendsto (ha n) (Eventually.of_forall (fun k => box w k n))
  · have h : Tendsto (fun k => approx w (k+1) n) atTop
        (𝓝 (rule (w n) (a (n-1)) (a (n+1)))) := by
      have t : Continuous (fun p : ℝ × ℝ => rule (w n) p.1 p.2) := by
        cases w n <;> simp [rule] <;> fun_prop
      have two := (ha (n-1)).prodMk_nhds (ha (n+1))
      simpa only [Function.comp_def,approx] using (t.tendsto (a (n-1),a (n+1))).comp two
    exact tendsto_nhds_unique ((ha n).comp (tendsto_add_atTop_nat 1)) h

end
end DeepThought.PhaseBranch
