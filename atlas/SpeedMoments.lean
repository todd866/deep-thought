import Replication

namespace DeepThought.SpeedMoments
open Real Finset PopulationGain
noncomputable section

theorem cosineAcceleration {n : ℕ} (s : Flow n) (t : ℝ) (i : Fin n) :
    HasDerivAt (fun r => -sin (s.a r i) * s.v r i)
      (C (s.a t) * (1 - cos (s.a t i)^2) - (s.v t i)^2 * cos (s.a t i)) t := by
  convert ((s.da t i).sin.neg).mul (s.dv t i) using 1
  simp only [Pi.neg_apply]
  linear_combination -C (s.a t) * (sin_sq_add_cos_sq (s.a t i))

theorem speedRate {n : ℕ} (s : Flow n) (t : ℝ) (i : Fin n) :
    HasDerivAt (fun r => s.v r i ^ 2)
      (2 * C (s.a t) * (-sin (s.a t i) * s.v t i)) t := by
  convert (s.dv t i).pow 2 using 1
  ring

def M (S : Finset ℝ) (w : ℝ → ℝ) (k : ℕ) := ∑ x ∈ S, w x * x^k

theorem identify (S : Finset ℝ) (w : ℝ → ℝ)
    (h : ∀ j < S.card, M S w j = 0) : ∀ x ∈ S, w x = 0 := by
  induction S using Finset.induction_on generalizing w with
  | empty => simp
  | @insert a S ha ih =>
    rw [card_insert_of_notMem ha] at h
    have step : ∀ j < S.card, M S (fun x => w x * (x-a)) j = 0 := by
      intro j hj
      have e : M (insert a S) (fun x => w x * (x-a)) j =
          M (insert a S) w (j+1) - a * M (insert a S) w j := by
        unfold M
        rw [mul_sum, ← sum_sub_distrib]
        apply sum_congr rfl
        intro x _
        rw [pow_succ]
        ring
      rw [h (j+1) (by omega), h j (by omega)] at e
      simpa [M, ha] using e
    have rest : ∀ x ∈ S, w x = 0 := by
      intro x hx
      exact (mul_eq_zero.mp (ih _ step x hx)).resolve_right
        (sub_ne_zero.mpr (fun e => ha (e ▸ hx)))
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · have e := h 0 (by omega)
      simpa [M, ha, sum_eq_zero rest] using e
    exact rest x hx

theorem decode (S : Finset ℝ) (w : ℝ → ℝ) (b : ℕ → ℕ → ℝ)
    (h : ∀ k < S.card, (-1:ℝ)^k * M S w k +
      ∑ j ∈ range k, b k j * M S w j = 0) : ∀ x ∈ S, w x = 0 := by
  apply identify S w
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    have lower : ∑ j ∈ range k, b k j * M S w j = 0 := by
      apply sum_eq_zero
      intro j hj
      have lt := mem_range.mp hj
      rw [ih j lt (by omega), mul_zero]
    have e := h k hk
    rw [lower, add_zero] at e
    exact (mul_eq_zero.mp e).resolve_left (pow_ne_zero _ (by norm_num))

end
end DeepThought.SpeedMoments
