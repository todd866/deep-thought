import Mathlib
import DyadicClock
namespace DeepThought.ClockLiftCost
open DeepThought.ClockCompletion DeepThought.DyadicClock

-- Continuous ambient phases are measured in turns. Integers disappear
-- at readout, but count toward actual motion of the unwrapped phase.
noncomputable def timeAt (k n : ℕ) : ℝ := (n : ℝ) / 2^k
noncomputable def phase (k n : ℕ) : ℝ := ((move dial k n bank 0 1 : ℕ) : ℝ) / 3
def fits (f : ℝ → ℝ) (k : ℕ) (ε : ℝ) :=
  ∀ n : ℕ, ∃ z : ℤ, |f (timeAt k n) - phase k n - z| ≤ ε
noncomputable def spin (K : ℕ) (t : ℝ) : ℝ := (-1:ℝ)^K * 2^K * t / 3

private theorem sign (k : ℕ) : (-1:ℤ)^k = 1 ∨ (-1:ℤ)^k = -1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ]; rcases ih with h|h <;> simp [h]

private theorem winding (k K : ℕ) (le : k ≤ K) :
    ∃ z : ℤ, (-1:ℤ)^K * 2^(K-k) = 2^k + 3*z := by
  induction K, le using Nat.le_induction with
  | base =>
    rw [Nat.sub_self,pow_zero,mul_one]
    induction k with
    | zero => exact ⟨0,by norm_num⟩
    | succ k ih =>
      obtain ⟨z,h⟩ := ih
      exact ⟨-z - 2^k,by rw [pow_succ,pow_succ,h]; ring⟩
  | succ K le ih =>
    obtain ⟨z,h⟩ := ih
    refine ⟨-2*z-2^k,?_⟩
    rw [show K+1-k=K-k+1 by omega,pow_succ,pow_succ 2 (K-k)]
    linear_combination -2*h

private theorem representation (k n : ℕ) :
    ∃ z : ℤ, phase k n = (-1:ℝ)^k * n / 3 + z := by
  obtain ⟨z,h⟩ := winding k k le_rfl
  simp only [Nat.sub_self,pow_zero,mul_one] at h
  let q := n*2^k / 3
  have e : ((n*2^k%3 : ℕ) : ℤ) + 3*(q:ℤ) = (n:ℤ)*2^k := by
    exact_mod_cast Nat.mod_add_div (n*2^k) 3
  have b : ((n*2^k%3 : ℕ) : ℤ) = (-1:ℤ)^k*n+3*(-(q:ℤ)-z*n) := by
    rw [h]; linear_combination e
  refine ⟨-(q:ℤ)-z*n,?_⟩
  change ((0+n*(3/2+1)^k)%3 : ℕ) / (3:ℝ) = _
  rw [Nat.zero_add,show (3:ℕ)/2+1=2 by decide]
  generalize (n*2^k%3 : ℕ) = R at b ⊢
  have a := congrArg (fun i : ℤ => (i:ℝ)) b
  push_cast at a ⊢
  linarith

theorem exact (K k : ℕ) (le : k ≤ K) : fits (spin K) k 0 := by
  intro n
  obtain ⟨z,h⟩ := winding k K le
  obtain ⟨u,e⟩ := representation k n
  obtain ⟨v,g⟩ := winding k k le_rfl
  simp only [Nat.sub_self,pow_zero,mul_one] at g
  have a : (-1:ℝ)^K * 2^(K-k) = (-1:ℝ)^k + 3*((z:ℝ)-v) := by
    exact_mod_cast (show (-1:ℤ)^K * 2^(K-k) = (-1:ℤ)^k + 3*(z-v) by omega)
  refine ⟨(z-v)*n-u,?_⟩
  have s : spin K (timeAt k n) = ((-1:ℝ)^K * 2^(K-k))*n/3 := by
    unfold spin timeAt
    rw [show (2:ℝ)^K = 2^(K-k)*2^k by rw [← pow_add,Nat.sub_add_cancel le]]
    field_simp
  rw [s,a,e]
  push_cast
  ring_nf
  simp

private theorem separated (k n : ℕ) (m : ℤ) :
    1/3 ≤ |phase k (n+1) - phase k n + (m:ℝ)| := by
  obtain ⟨a,h⟩ := representation k (n+1)
  obtain ⟨b,e⟩ := representation k n
  have z : (-1:ℤ)^k+3*(a-b+m) ≤ -1 ∨ 1 ≤ (-1:ℤ)^k+3*(a-b+m) := by
    have := sign k; omega
  rw [h,e,le_abs]
  push_cast
  rcases z with z|z
  · right
    have r : (-1:ℝ)^k+3*((a:ℝ)-b+m) ≤ -1 := by exact_mod_cast z
    linarith
  · left
    have r : 1 ≤ (-1:ℝ)^k+3*((a:ℝ)-b+m) := by exact_mod_cast z
    linarith

theorem stepCost {f : ℝ → ℝ} {k : ℕ} {ε : ℝ} (h : fits f k ε) (n : ℕ) :
    1/3 - 2*ε ≤ |f (timeAt k (n+1)) - f (timeAt k n)| := by
  obtain ⟨a,ha⟩ := h (n+1)
  obtain ⟨b,hb⟩ := h n
  have e := separated k n (a-b)
  rw [abs_le] at ha hb
  rw [le_abs] at e ⊢
  push_cast at e
  rcases e with e|e
  · left; linarith
  · right; linarith

noncomputable def travel (f : ℝ → ℝ) (k : ℕ) :=
  ∑ n ∈ Finset.range (2^k), |f (timeAt k (n+1)) - f (timeAt k n)|

theorem lower {f : ℝ → ℝ} {k : ℕ} {ε : ℝ} (h : fits f k ε) :
    (2:ℝ)^k * (1/3-2*ε) ≤ travel f k := by
  unfold travel
  simpa [mul_sub] using (Finset.sum_le_sum (s:=Finset.range (2^k)) (fun n _ => stepCost h n))

theorem sharp (k : ℕ) : Continuous (spin k) ∧ travel (spin k) k = (2:ℝ)^k / 3 := by
  constructor
  · unfold spin; fun_prop
  have sample (n : ℕ) : spin k (timeAt k n) = (-1:ℝ)^k * n / 3 := by
    unfold spin timeAt; field_simp
  have cost (n : ℕ) : |spin k (timeAt k (n+1)) - spin k (timeAt k n)| = 1/3 := by
    rw [sample,sample,Nat.cast_add,Nat.cast_one,
      show (-1:ℝ)^k * (n+1)/3 - (-1:ℝ)^k * n/3 = (-1:ℝ)^k / 3 by ring]
    simp [abs_div,abs_pow]
  unfold travel
  simp [cost,div_eq_mul_inv]

-- Three distinct integer marks cannot fit strictly within one mark
-- of a common centre after choosing arbitrary whole-turn offsets.
private theorem impossible (x : ℝ) (k : ℕ)
    (near : ∀ n : ℕ, n ≤ 2 → ∃ z : ℤ, |x - ((-1:ℝ)^k * n + 3*z)| < 1) : False := by
  obtain ⟨a,ha⟩ := near 0 (by decide)
  obtain ⟨b,hb⟩ := near 1 (by decide)
  obtain ⟨c,hc⟩ := near 2 (by decide)
  have pair (u v : ℤ) (hu : |x-u| < 1) (hv : |x-v| < 1) : |u-v| < 2 := by
    rw [abs_lt] at hu hv
    have e : |(u:ℝ)-v| < 2 := by rw [abs_lt]; constructor <;> linarith
    exact_mod_cast e
  have A : |x - ((3*a : ℤ):ℝ)| < 1 := by simpa using ha
  have B : |x - (((-1:ℤ)^k+3*b : ℤ):ℝ)| < 1 := by simpa using hb
  have C : |x - (((-1:ℤ)^k*2+3*c : ℤ):ℝ)| < 1 := by simpa using hc
  have ab := abs_lt.mp (pair _ _ A B)
  have bc := abs_lt.mp (pair _ _ B C)
  have ac := abs_lt.mp (pair _ _ A C)
  rcases sign k with e|e <;> rw [e] at ab bc ac <;> omega

theorem obstruction {f : ℝ → ℝ} {ε : ℝ} (small : ε < 1/3)
    (all : ∀ k, fits f k ε) : ¬ ContinuousAt f 0 := by
  intro cont
  obtain ⟨δ,pos,near⟩ := Metric.continuousAt_iff.mp cont (1/3-ε) (by linarith)
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (half_pos pos) (show (1:ℝ)/2 < 1 by norm_num)
  rw [div_pow,one_pow] at hk
  apply impossible (3*f 0) k
  intro n hn
  have short : dist (timeAt k n) 0 < δ := by
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (by unfold timeAt; positivity)]
    have le : (n:ℝ) / 2^k ≤ 2 / 2^k :=
      div_le_div_of_nonneg_right (by exact_mod_cast hn) (by positivity)
    rw [show (2:ℝ) / 2^k = 2*(1/2^k) by ring] at le
    unfold timeAt; linarith
  have back := near short
  rw [Real.dist_eq,abs_lt] at back
  obtain ⟨a,h⟩ := all k n
  obtain ⟨b,e⟩ := representation k n
  rw [e,abs_le] at h
  refine ⟨a+b,?_⟩
  push_cast
  rw [abs_lt]; constructor <;> linarith

theorem threshold (ε : ℝ) :
    (∃ f : ℝ → ℝ, Continuous f ∧ ∀ k, fits f k ε) ↔ 1/3 ≤ ε := by
  constructor
  · rintro ⟨f,h,g⟩
    exact le_of_not_gt (fun lt => obstruction lt g h.continuousAt)
  · intro le
    refine ⟨fun _ => 0,continuous_const,?_⟩
    intro k n
    let r : ℕ := move dial k n bank 0 1
    have lt : r < 3 := Nat.mod_lt _ (by decide : 0 < 3)
    change ∃ z : ℤ, |(0:ℝ) - (r:ℝ)/3 - z| ≤ ε
    rcases (show r=0 ∨ r=1 ∨ r=2 by omega) with h|h|h
    · exact ⟨0,by rw [h]; norm_num; linarith⟩
    · exact ⟨0,by rw [h]; norm_num; linarith⟩
    · exact ⟨-1,by rw [h]; norm_num; linarith⟩
end DeepThought.ClockLiftCost
