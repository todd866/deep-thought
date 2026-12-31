import Mathlib

noncomputable section
namespace DeepThought.PlaneReadout
open Real Finset

-- A small set of early or low-frequency readings. The rest are weak.
theorem amplification {P m : ℕ} (h : m < P)
    (read : (Fin P → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (size : (Fin P → ℝ) → ℝ) (a b H : ℝ) (hb : 0 ≤ b)
    (weak : ∀ x, read x = 0 → size x ≤ a * exp (-H) * ‖x‖)
    (recover : ∀ x, ‖x‖ ≤ b * size x) :
    exp H ≤ b * a := by
  have hn : ¬ Function.Injective read := by
    intro inj
    have e := LinearMap.finrank_le_finrank_of_injective inj
    simp only [Module.finrank_pi, Fintype.card_fin] at e
    omega
  rw [injective_iff_map_eq_zero] at hn
  push Not at hn
  obtain ⟨x, hx, ne⟩ := hn
  have eq := (recover x).trans (mul_le_mul_of_nonneg_left (weak x hx) hb)
  rw [← mul_assoc, ← mul_assoc, exp_neg, ← div_eq_mul_inv] at eq
  have h1 := (le_mul_iff_one_le_left (norm_pos_iff.mpr ne)).mp eq
  simpa using (le_div_iff₀ (exp_pos H)).mp h1

theorem heat_tail {a b H : ℝ} (ha : b ≤ a) (low : H ≤ b) :
    |exp (-b) - exp (-a)| ≤ exp (-H) := by
  rw [abs_of_nonneg (sub_nonneg.mpr (exp_le_exp.mpr (by linarith)))]
  exact (sub_le_self _ (exp_pos _).le).trans (exp_le_exp.mpr (by linarith))

theorem address_budget {K F T : ℝ} (hK : 0 < K) (hF : 0 < F)
    (hT : 1 ≤ T) :
    (K * Real.sqrt (T / F))^2 * F = K^2 * T := by
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  field_simp

-- Counts with a per-frame bound C/t. Time here starts at 1.
theorem retained {F : ℕ} (counts : ℕ → ℕ) (C : ℝ)
    (per : ∀ t ∈ range F, (counts t : ℝ) ≤ C / ((t:ℝ)+1)) :
    ((∑ t ∈ range F, counts t : ℕ) : ℝ) ≤
      C * ∑ t ∈ range F, (1:ℝ) / ((t:ℝ)+1) := by
  rw [Nat.cast_sum, mul_sum]
  exact sum_le_sum fun t ht => by simpa [div_eq_mul_inv] using per t ht

theorem price {P m : ℕ} (h : m < P)
    (read : (Fin P → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (size : (Fin P → ℝ) → ℝ) (a b H : ℝ) (hb : 0 ≤ b)
    (weak : ∀ x, read x = 0 → size x ≤ a * exp (-H) * ‖x‖)
    (recover : ∀ x, ‖x‖ ≤ b * size x) :
    H ≤ log (b * a) := by
  have e := amplification h read size a b H hb weak recover
  simpa using log_le_log (exp_pos H) e

-- Polarisation A=(0,1,0), B=(0,-k,j)/K and p=(H,0,0).
theorem carrier (H i j k K : ℝ) :
    j * (-k) + k*j = 0 ∧
    H^2 + ((i-H)^2+j^2+k^2) - (i^2+j^2+k^2) = 2*H*(H-i) ∧
    -(j * (i * (-k/K) - j*0))/2 = i*j*k/(2*K) := by
  refine ⟨?_, ?_, ?_⟩ <;> ring

theorem heat_split (h z d : ℝ) :
    exp (-(h+z)) - exp (-(h+z+d)) =
      exp (-h) * (1 - exp (-d)) * exp (-z) := by
  simp only [neg_add, exp_add]
  ring

def moment {ι : Type*} (S : Finset ι) (z c : ι → ℝ) (t : ℕ) :=
  ∑ i ∈ S, c i * z i ^ t

theorem eliminate {ι : Type*} (S : Finset ι) (z c : ι → ℝ) (a : ℝ) (t : ℕ) :
    moment S z (fun i => c i * (z i - a)) t =
      moment S z c (t+1) - a * moment S z c t := by
  unfold moment
  rw [mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [pow_succ]
  ring

-- Vandermonde injectivity, for any number of distinct normal heat rates.
theorem unique {ι : Type*} (z : ι → ℝ) (hz : Function.Injective z)
    (S : Finset ι) (c : ι → ℝ)
    (zero : ∀ t < S.card, moment S z c t = 0) :
    ∀ i ∈ S, c i = 0 := by
  classical
  induction S using Finset.induction_on generalizing c with
  | empty => simp
  | @insert a S ha ih =>
    have sub : ∀ t < S.card, moment S z (fun i => c i * (z i - z a)) t = 0 := by
      intro t ht
      rw [card_insert_of_notMem ha] at zero
      have e := eliminate (insert a S) z c (z a) t
      rw [zero (t+1) (by omega), zero t (by omega)] at e
      simpa [moment, sum_insert ha] using e
    have clear : ∀ i ∈ S, c i = 0 := by
      intro i hi
      have h := ih _ sub i hi
      have ne : z i ≠ z a := fun he => ha ((hz he) ▸ hi)
      exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr ne)
    intro i hi
    rcases mem_insert.mp hi with rfl | h
    · have e := zero 0 (by simp [ha])
      have es : ∑ x ∈ S, c x = 0 := sum_eq_zero clear
      simpa [moment, sum_insert ha, es] using e
    · exact clear i h

theorem renewed (u v g x : ℝ) (hg : g ≠ 0) :
    ((u*v+g*x) - u*v) / g = x := by
  field_simp
  ring

-- Affine spacing under the exponential on the normal-frequency interval.
theorem separated {a b : ℝ} (hab : a ≤ b) (hb : b ≤ 1) :
    exp (-1) * (b-a) ≤ exp (-a) - exp (-b) := by
  calc
    _ ≤ exp (-b) * (b-a) :=
      mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith)) (by linarith)
    _ ≤ exp (-b) * (exp (b-a) - 1) :=
      mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (b-a)]) (exp_pos _).le
    _ = _ := by rw [mul_sub, ← exp_add, show -b+(b-a) = -a by ring, mul_one]

theorem refresh_error {ε u g e f : ℝ} (he : |e| ≤ ε) (hf : |f| ≤ ε)
    (hu : |u| ≤ 1) (hg : 0 < g) :
    |(f-u*e)/g| ≤ (2*ε)/g := by
  rw [abs_div, abs_of_pos hg]
  apply div_le_div_of_nonneg_right _ hg.le
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  have := mul_le_mul hu he (abs_nonneg _) (zero_le_one : (0:ℝ) ≤ 1)
  linarith

-- An extra carrier pulse cancels each old quadratic output at the end
-- of a block. It uses the original input, never a decoded estimate.
theorem cancel_block (z w v x : ℝ) (hw : w ≠ 1) :
    z * (v * x) + z * (1-w) * (-(v*x)/(1-w)) = 0 := by
  have h : 1-w ≠ 0 := sub_ne_zero.mpr hw.symm
  field_simp
  ring

theorem refresh_floor {a F J C d : ℝ}
    (hj : 0 < J) (cost : exp (a^2*F/J) ≤ C) (budget : C ≤ exp d) :
    a^2 * F ≤ J * d := by
  have t := (exp_le_exp.mp (cost.trans budget))
  simpa only [mul_comm d J] using (div_le_iff₀ hj).mp t

end DeepThought.PlaneReadout
