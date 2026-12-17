import ObserverSearch

noncomputable section
namespace DeepThought.ObserverEdge
open Finset ObserverSearch

theorem split {d : ℕ} (x : Fin (d+1) → ℝ) (f : ℝ → ℝ) :
    ∑ s : Sign (d+1), f (score x s) =
      ∑ s : Sign d, (f (x 0 + score (fun i => x i.succ) s) +
        f (-x 0 + score (fun i => x i.succ) s)) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (d+1) => Bool))
    (fun s => f (score x s)), Fintype.sum_prod_type, Fintype.sum_bool, ← sum_add_distrib]
  apply sum_congr rfl
  intro s _
  simp [score, Fin.sum_univ_succ, Fin.consEquiv]

theorem moments {d : ℕ} (x : Fin d → ℝ) :
    (∑ s : Sign d, score x s ^ 2) = (2:ℝ)^d * (∑ i, x i ^ 2) ∧
    (∑ s : Sign d, score x s ^ 4) ≤ 3 * (2:ℝ)^d * (∑ i, x i ^ 2)^2 := by
  induction d with
  | zero => simp [score]
  | succ d ih =>
    let y : Fin d → ℝ := fun i => x i.succ
    obtain ⟨a,b⟩ := ih y
    rw [split x (fun z => z^2),split x (fun z => z^4),Fin.sum_univ_succ]
    have two (z : ℝ) : (x 0 + z)^2 + (-x 0 + z)^2 = 2*(x 0)^2 + 2*z^2 := by ring
    have four (z : ℝ) : (x 0 + z)^4 + (-x 0 + z)^4 =
        2*(x 0)^4 + 12*(x 0)^2*z^2 + 2*z^4 := by ring
    simp only [two,four,sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul]
    have size : (Fintype.card (Sign d) : ℝ) = 2^d := by simp [Sign]
    rw [size,pow_succ (2:ℝ) d]
    unfold y at a b
    rw [a]
    constructor
    · ring
    · nlinarith [mul_nonneg (by positivity : (0:ℝ) ≤ 2^d) (by positivity : 0 ≤ (x 0)^4)]

theorem absolute {d : ℕ} (x : Fin d → ℝ) (unit : ∑ i, x i ^ 2 = 1) :
    (2:ℝ)^d ≤ 4 * ∑ s : Sign d, |score x s| := by
  have poly (z : ℝ) : 4*z^2 - z^4 ≤ 4*|z| := by
    have aux (u : ℝ) (hu : 0 ≤ u) : 4*u^2-u^4 ≤ 4*u := by
      have a : 0 ≤ u^3 - 4*u + 4 := by
        nlinarith [mul_nonneg hu (sq_nonneg (u-1)), sq_nonneg (4*u-5)]
      nlinarith [mul_nonneg hu a]
    have p := aux |z| (abs_nonneg z)
    rw [sq_abs, show |z|^4 = z^4 by rw [show 4 = 2*2 from rfl, pow_mul, pow_mul, sq_abs]] at p
    exact p
  have h := sum_le_sum (s := univ) (fun s _ => poly (score x s))
  rw [sum_sub_distrib,← mul_sum,← mul_sum] at h
  obtain ⟨a,b⟩ := moments x
  rw [unit] at a b
  linarith

theorem hazard {d : ℕ} (u : Fin d → ℝ) (budget : ∑ i, u i ^ 2 ≤ 1) :
    (∑ i, (max (u i) 0 + max (-u i) 0))^2 ≤ (d:ℝ) := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin d => (1:ℝ)) (fun i => |u i|)
  have e (i : Fin d) : max (u i) 0 + max (-u i) 0 = |u i| := by
    rcases le_total 0 (u i) with a|a
    · rw [max_eq_left a,max_eq_right (by linarith),abs_of_nonneg a,add_zero]
    · rw [max_eq_right a,max_eq_left (by linarith),abs_of_nonpos a,zero_add]
  simp only [e]
  simp at h
  exact h.trans (mul_le_of_le_one_right (by positivity) budget)

end DeepThought.ObserverEdge
