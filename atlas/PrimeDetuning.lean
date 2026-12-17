import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import PulseNoise
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.FieldSimp

namespace DeepThought.PrimeDetuning
open Real PulseNoise
noncomputable section

def left (m : ℕ) := (m:ℝ)*√2
def right (n : ℕ) := (n:ℝ)*√3

theorem identity (m n : ℕ) :
    (right n - left m)*(right n + left m) = ↑(3*n^2 : ℕ) - ↑(2*m^2 : ℕ) := by
  rw [mul_comm,← sq_sub_sq]
  unfold left right
  rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num),Real.sq_sqrt (by norm_num)]
  push_cast
  ring

theorem distinct (m n : ℕ) (hn : 0 < n) : 3*n^2 ≠ 2*m^2 := by
  intro h
  have e : (3:ℝ)*n^2 = 2*m^2 := by exact_mod_cast h
  have ir : Irrational (√6) := by rw [irrational_sqrt_ofNat_iff]; norm_num
  apply ir
  refine ⟨(2:ℚ)*m/n,?_⟩
  push_cast
  have hn' : (0:ℝ) < n := by positivity
  apply (div_eq_iff hn'.ne').mpr
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num)]
  linarith

theorem lower (m n : ℕ) (hn : 0 < n) :
    1 ≤ |right n - left m| * (right n + left m) := by
  have pos : 0 ≤ right n + left m := by unfold left right; positivity
  rw [← abs_of_nonneg pos, ← abs_mul,identity]
  rcases lt_or_gt_of_ne (distinct m n hn) with h|h
  · have e : (↑(3*n^2 : ℕ):ℝ) + 1 ≤ ↑(2*m^2 : ℕ) := by exact_mod_cast h
    exact le_trans (by linarith) (neg_le_abs _)
  · have e : (↑(2*m^2 : ℕ):ℝ) + 1 ≤ ↑(3*n^2 : ℕ) := by exact_mod_cast h
    exact le_trans (by linarith) (le_abs_self _)

theorem ladder (N : ℕ) : ∃ m n : ℕ, N < m ∧ N < n ∧ 3*n^2 = 2*m^2+1 := by
  induction N with
  | zero => exact ⟨1,1,by decide,by decide,by decide⟩
  | succ N ih =>
    obtain ⟨m,n,a,b,h⟩ := ih
    refine ⟨5*m+6*n,4*m+5*n,by omega,by omega,?_⟩
    nlinarith

theorem attained (N : ℕ) : ∃ m n : ℕ, N < m ∧ N < n ∧
    (right n - left m)*(right n + left m) = 1 := by
  obtain ⟨m,n,a,b,h⟩ := ladder N
  refine ⟨m,n,a,b,?_⟩
  rw [identity,h,Nat.cast_add,Nat.cast_one]
  ring

theorem bandwidth (m n : ℕ) (hn : 0 < n) (B : ℝ)
    (cap : right n + left m ≤ B) : 1 ≤ |right n - left m| * B :=
  (lower m n hn).trans (mul_le_mul_of_nonneg_left cap (abs_nonneg _))

theorem near (N : ℕ) (δ : ℝ) (hd : 0 < δ) :
    ∃ m n : ℕ, N < m ∧ N < n ∧ 0 < right n - left m ∧ right n - left m < δ := by
  obtain ⟨K,hK⟩ := exists_nat_gt (1/δ)
  obtain ⟨m,n,a,b,h⟩ := attained (max N K)
  have g : (K:ℝ) < n := by exact_mod_cast (lt_of_le_of_lt (le_max_right N K) b)
  have y : (n:ℝ) ≤ right n := by
    unfold right
    exact le_mul_of_one_le_right (by positivity) (by
      nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num),Real.sqrt_nonneg 3])
  have z : 0 ≤ left m := by unfold left; positivity
  have p : 1/δ < right n + left m := by linarith
  have w : 0 < right n + left m := lt_trans (by positivity) p
  refine ⟨m,n,lt_of_le_of_lt (le_max_left _ _) a,lt_of_le_of_lt (le_max_left _ _) b,?_,?_⟩
  · exact pos_of_mul_pos_left (by rw [h]; norm_num) w.le
  · apply lt_of_mul_lt_mul_right _ w.le
    rw [h,mul_comm δ]
    exact (div_lt_iff₀ hd).mp p

theorem shared_record (N : ℕ) (T ε : ℝ) (ht : 0 < T) (he : 0 < ε) :
    ∃ m n : ℕ, N < m ∧ N < n ∧ left m < right n ∧
      Ambiguous (fun t : Set.Icc (-T) T => cos (right n * t.val))
        (fun t => cos (left m * t.val)) ε := by
  obtain ⟨m,n,a,b,p,h⟩ := near N (2*ε/T) (by positivity)
  refine ⟨m,n,a,b,sub_pos.mp p,(midpoint _ _ _).mpr ?_⟩
  intro t
  apply le_trans (Real.abs_cos_sub_cos_le _ _)
  rw [← sub_mul,abs_mul,abs_of_pos p]
  exact (mul_le_mul_of_nonneg_left (abs_le.mpr t.property) p.le).trans
    ((lt_div_iff₀ ht).mp h).le

def locked (m n : ℕ) (K : ℝ) := ∃ θ : ℝ, right n - left m = K * sin θ

theorem fixed_coupling (K : ℝ) (pos : 0 < K) (N : ℕ) :
    ∃ m n : ℕ, N < m ∧ N < n ∧ locked m n K := by
  obtain ⟨m,n,a,b,p,h⟩ := near N K pos
  have r := (div_lt_iff₀ pos).mpr (show right n - left m < 1*K by linarith)
  refine ⟨m,n,a,b,arcsin ((right n - left m)/K),?_⟩
  rw [sin_arcsin (by linarith [div_pos p pos]) r.le, mul_div_cancel₀ _ pos.ne']

theorem scaled_threshold (k : ℝ) (hk : 0 ≤ k) :
    (∀ N : ℕ, ∃ m n : ℕ, N < m ∧ N < n ∧ locked m n (k/(right n + left m))) ↔
    1 ≤ k := by
  constructor
  · intro h
    obtain ⟨m,n,_,hn,θ,eq⟩ := h 0
    have hsum : 0 < right n + left m := by unfold right left; positivity
    have l := lower m n hn
    rw [eq,abs_mul,abs_of_nonneg (div_nonneg hk hsum.le),mul_right_comm,
      div_mul_cancel₀ _ hsum.ne'] at l
    exact l.trans (mul_le_of_le_one_right hk (abs_sin_le_one _))
  · intro h N
    obtain ⟨m,n,a,b,e⟩ := attained N
    have p : 0 < k := by linarith
    have hn : 0 < n := by omega
    have hs : 0 < right n + left m := by unfold right left; positivity
    refine ⟨m,n,a,b,arcsin (1/k),?_⟩
    rw [sin_arcsin (by linarith [one_div_pos.mpr p]) ((div_le_iff₀ p).mpr (by linarith))]
    field_simp
    linarith

end
end DeepThought.PrimeDetuning
