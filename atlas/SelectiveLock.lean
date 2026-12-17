import PrimeCapture
import Mathlib.RingTheory.Algebraic.LinearIndependent

namespace DeepThought.SelectiveLock
open Real Filter PrimeCapture
open scoped Topology
noncomputable section

def freq (c : ℝ) (n : ℕ) := (c + n)⁻¹
def gap (c : ℝ) (n : ℕ) := freq c (2*n) - freq c (2*n+1)

theorem independent (c : ℝ) (h : Transcendental ℚ c) :
    LinearIndependent ℚ (freq c) := by
  have inj : Function.Injective (fun n : ℕ => -(n : ℚ)) := by
    intro i j eq
    simpa using eq
  simpa [freq,Function.comp_def] using! h.linearIndependent_sub_inv.comp _ inj

theorem formula {c : ℝ} (hc : 0 < c) (n : ℕ) :
    gap c n = 1 / ((c+2*n)*(c+2*n+1)) := by
  unfold gap freq
  push_cast
  rw [← add_assoc c]
  field_simp
  ring

theorem falling {c : ℝ} (hc : 0 < c) : StrictAnti (gap c) := by
  intro i j hij
  rw [formula hc, formula hc]
  have e : (i : ℝ) < j := by exact_mod_cast hij
  apply one_div_lt_one_div_of_lt (by positivity)
  have a : c+2*i < c+2*j := by linarith
  exact (mul_lt_mul_of_pos_right a (by positivity : 0 < c+2*i+1)).trans (mul_lt_mul_of_pos_left (by linarith) (by positivity))

theorem cutoff {c : ℝ} (hc : 0 < c) (N : ℕ) :
    ∃ K : ℝ, 0 < K ∧ (∀ i ≤ N, ∀ θ : ℝ, 0 < gap c i - K*sin θ) ∧
      ∀ i > N, 0 < gap c i ∧ gap c i < K := by
  have pos (i : ℕ) : 0 < gap c i := by rw [formula hc]; positivity
  have h := falling hc (Nat.lt_succ_self N)
  let K := (gap c N + gap c (N+1))/2
  have p : 0 < K := by unfold K; have := pos (N+1); linarith
  refine ⟨K,p,?_,?_⟩
  · intro i hi θ
    have a := mul_le_mul_of_nonneg_left (sin_le_one θ) p.le
    have b := (falling hc).antitone hi
    have d : K < gap c N := by unfold K; linarith
    linarith
  · intro i hi
    have b := (falling hc).antitone (show N+1 ≤ i from hi)
    exact ⟨pos i, by unfold K; linarith⟩

theorem capture_tail {d K : ℝ} (hd : 0 < d) (h : d < K) (r : ℝ) (hr : 0 < r) :
    ∃ θ : ℝ → ℝ, ∃ L : ℝ, StrictAnti θ ∧
      (∀ t, HasDerivAt θ (d - K*sin (θ t)) t) ∧
      Tendsto θ atTop (𝓝 L) ∧ d = K*sin L ∧
      θ 0 = 2*arctan (blend (K/d - √((K/d)^2-1)) (K/d + √((K/d)^2-1)) r) := by
  let k := K/d
  let a := k - √(k^2-1)
  let b := k + √(k^2-1)
  let S := 1/d
  have hs : 0 < S := by unfold S; positivity
  have hk : 1 < k := (one_lt_div hd).mpr h
  have p : 0 < k^2-1 := by nlinarith
  have lt : a < b := by unfold a b; linarith [Real.sqrt_pos.mpr p]
  have ab : a*b = 1 := by
    unfold a b
    nlinarith [Real.sq_sqrt p.le]
  have sum : (a+b)/2 = k := by unfold a b; ring
  have eq : 1/S = d := by simp [S]
  have scale : k/S = K := by unfold k S; field_simp
  have hv : 0 < (b-a)/(2*S) := div_pos (by linarith) (by positivity)
  refine ⟨angle a b r ((b-a)/(2*S)), 2*arctan a, (approaching a b r _ lt hr hv).1,
    ?_, limit a b r _ hv, ?_, ?_⟩
  · intro t
    have z := ode a b r S hr hs ab t
    dsimp only at z
    rw [sum,scale,eq] at z
    exact z
  · rw [← eq,← scale,half_sine]
    field_simp
    nlinarith [congrArg (fun z : ℝ => z*a) sum]
  · simp [angle,weight,a,b,k]

end
end DeepThought.SelectiveLock
