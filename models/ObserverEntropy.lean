import ObserverCube
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace DeepThought.ObserverEntropy
open ObserverCube Real

theorem goodTime (n : ℕ) :
    ∃ t : ℝ, 1/2 ≤ |sin t| ∧ |sin (2^n*t)| = 1 := by
  cases n with
  | zero => exact ⟨π/2, by norm_num, by simp⟩
  | succ n =>
    let u : ℝ := (π/2)/2^(n+1)
    have h : (2:ℝ)^(n+1)*u = π/2 := by unfold u; field_simp
    by_cases ok : 1/2 ≤ |sin u|
    · exact ⟨u, ok, by rw [h, sin_pi_div_two, abs_one]⟩
    refine ⟨u+π/2, ?_, ?_⟩
    · rw [sin_add_pi_div_two]
      by_contra! bad
      have a := abs_lt.mp (lt_of_not_ge ok)
      have b := abs_lt.mp bad
      nlinarith [sin_sq_add_cos_sq u]
    · rw [mul_add,h,show (2:ℝ)^(n+1)*(π/2) = (↑(2^n : ℕ):ℝ)*π by push_cast; ring,
        sin_add_nat_mul_pi, sin_pi_div_two, mul_one, abs_pow]
      norm_num

theorem isolate (b c : Code) (n : ℕ) (t : ℝ) (agree : ∀ i < n, b i = c i)
    (peak : |sin (2^n*t)| = 1) :
    |hidden b t-hidden c t| = (1/4:ℝ)^n * |digit (b n)-digit (c n)| := by
  induction n generalizing b c t with
  | zero =>
    simp only [pow_zero,one_mul] at peak ⊢
    have hz : cos t = 0 := by
      have h := congrArg (fun x : ℝ => x^2) peak
      simp only [sq_abs] at h
      nlinarith [sin_sq_add_cos_sq t]
    have z : sin (2*t) = 0 := by rw [sin_two_mul, hz]; ring
    rw [splitSeries, splitSeries c, vanishes _ _ z, vanishes _ _ z,
        add_sub_add_right_eq_sub, ← sub_mul, abs_mul, peak, mul_one]
  | succ n ih =>
    rw [pow_succ, mul_assoc] at peak
    have a := ih (shift b) (shift c) (2*t) (fun i hi => agree (i+1) (by omega)) peak
    rw [splitSeries, splitSeries c, agree 0 (by omega), add_sub_add_left_eq_sub,
        ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<1/4), a, pow_succ', mul_assoc]
    rfl

theorem separate (b c : Code) (n : ℕ) (agree : ∀ i < n, b i = c i) :
    ∃ t, (1/2:ℝ)*(1/4)^n * |digit (b n)-digit (c n)| ≤ |signal b t-signal c t| := by
  obtain ⟨t,lo,h⟩ := goodTime n
  refine ⟨t, ?_⟩
  unfold signal
  rw [← mul_sub, add_sub_add_left_eq_sub,abs_mul,isolate b c n t agree h,mul_assoc]
  exact mul_le_mul_of_nonneg_right lo (by positivity)

theorem approximation (b c : Code) (n : ℕ) (t δ : ℝ)
    (close : ∀ i < n, (1/4:ℝ)^i * |digit (b i)-digit (c i)| ≤ δ) :
    |hidden b t - hidden c t| ≤ n*δ + (1/4:ℝ)^n * (8/3) := by
  induction n generalizing b c t δ with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, zero_add, pow_zero, one_mul]
    exact (abs_sub _ _).trans (by linarith [(bounded b t).2, (bounded c t).2])
  | succ n ih =>
    have h := ih (shift b) (shift c) (2*t) (4*δ) (by
      intro i hi
      have a := close (i+1) (by omega)
      rw [pow_succ] at a
      unfold shift
      linarith)
    have z := close 0 (by omega)
    simp only [pow_zero,one_mul] at z
    rw [splitSeries, splitSeries c, add_sub_add_comm, ← sub_mul, ← mul_sub]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<1/4), Nat.cast_succ, pow_succ]
    linarith [mul_le_of_le_one_right (abs_nonneg (digit (b 0)-digit (c 0))) (abs_sin_le_one t)]

theorem cover (b c : Code) (m : ℕ)
    (close : ∀ i < m+1, (1/4:ℝ)^i * |digit (b i)-digit (c i)| ≤
      (1/4:ℝ)^m / (3*(m+1))) (t : ℝ) :
    |signal b t - signal c t| ≤ (1/4:ℝ)^m := by
  unfold signal
  rw [← mul_sub, add_sub_add_left_eq_sub, abs_mul]
  apply (mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one t)).trans
  apply (approximation b c _ t _ close).trans
  rw [Nat.cast_succ, pow_succ]
  field_simp
  nlinarith

end DeepThought.ObserverEntropy
