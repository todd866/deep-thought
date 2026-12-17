import ObserverMenu
import Mathlib.LinearAlgebra.Dimension.Constructions

noncomputable section
namespace DeepThought.ObserverModes
open Real Finset

-- Apply to the linear map of samples on the all-zero branch.
theorem invisible {d k : ℕ} (A : (Fin d → ℝ) →ₗ[ℝ] (Fin k → ℝ)) (h : k < d) :
    ∃ v, v ≠ 0 ∧ A v = 0 := by
  by_contra! bad
  have inj : Function.Injective A := by
    intro x y e
    by_contra ne
    exact bad (x-y) (sub_ne_zero.mpr ne) (by rw [map_sub,e,sub_self])
  have z := LinearMap.finrank_le_finrank_of_injective inj
  simp at z
  omega

theorem telescope (n : ℕ) (x : ℝ) :
    2*sin x * (∑ i ∈ range n, cos ((2*(i:ℝ)+1)*x)) = sin (2*n*x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih]
    push_cast
    have h := sin_add ((2*(n:ℝ)+1)*x) x
    have g := sin_sub ((2*(n:ℝ)+1)*x) x
    rw [show (2*(n:ℝ)+1)*x+x = 2*(n+1)*x by ring] at h
    rw [show (2*(n:ℝ)+1)*x-x = 2*n*x by ring] at g
    linarith

theorem vanish (n m : ℕ) (pos : 0 < m) (lt : m < 2*n) :
    ∑ i ∈ range n, cos ((2*(i:ℝ)+1)*(m*π/(2*n))) = 0 := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hm : (m:ℝ) < 2*n := by exact_mod_cast lt
  have u : (m:ℝ)*π/(2*n) < π := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [mul_lt_mul_of_pos_right hm pi_pos]
  have v := sin_pos_of_pos_of_lt_pi (by positivity) u
  have h := telescope n (m*π/(2*n))
  rw [mul_div_cancel₀ _ (by positivity), sin_nat_mul_pi] at h
  exact (mul_eq_zero.mp h).resolve_left (by positivity)

def angle (n i j : ℕ) := (2*(i:ℝ)+1)*(j*π/(2*n))

theorem rowDot (n j k : ℕ) (hj : j < 2*n) (hk : k ≤ j) :
    (∑ i ∈ range n, (cos (angle n i j)*cos (angle n i k) +
      sin (angle n i j)*sin (angle n i k))) = if j = k then (n:ℝ) else 0 := by
  simp_rw [← cos_sub]
  by_cases e : j = k
  · subst k
    simp
  rw [ite_eq_right e]
  have z (i : ℕ) : angle n i j - angle n i k =
      (2*(i:ℝ)+1)*(((j-k:ℕ):ℝ)*π/(2*n)) := by
    unfold angle
    rw [Nat.cast_sub hk]
    ring
  simp_rw [z]
  exact vanish n (j-k) (by omega) (by omega)

theorem peak {n : ℕ} (hn : 0 < n) (y : Fin (2*n) → ℝ)
    (energy : ∑ j, y j ^ 2 = (n:ℝ)) : ∃ j, 1/2 < |y j| := by
  by_contra! h
  have b := sum_le_sum (s := univ) (fun j _ =>
    show y j ^ 2 ≤ (1:ℝ)/4 by nlinarith [sq_abs (y j), h j, abs_nonneg (y j)])
  rw [energy] at b
  simp at b
  linarith [show (0:ℝ) < n by positivity]

-- Grow an inverse image by picking the better sign for each column.
theorem signEnergy {d : ℕ} (B : Fin d → Fin d → ℝ) (s : Finset (Fin d)) :
    ∃ e : Fin d → ℝ, (∀ i, |e i| = 1) ∧
      (∑ i ∈ s, ∑ j, B i j ^ 2) ≤ ∑ j, (∑ i ∈ s, e i * B i j)^2 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 1, by simp, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨e,he,b⟩ := ih
    let u := fun j => ∑ k ∈ s, e k * B k j
    have step (a : ℝ) (ha : |a| = 1)
        (h : (∑ j, B i j ^ 2) + (∑ j, u j ^ 2) ≤ ∑ j, (a*B i j + u j)^2) :
        ∃ f : Fin d → ℝ, (∀ k, |f k| = 1) ∧
          (∑ k ∈ insert i s, ∑ j, B k j ^ 2) ≤
            ∑ j, (∑ k ∈ insert i s, f k * B k j)^2 := by
      let f := fun k => if k = i then a else e k
      have z (j : Fin d) : (∑ k ∈ insert i s, f k * B k j) = a*B i j + u j := by
        rw [sum_insert hi]
        have eq : (∑ k ∈ s, f k * B k j) = u j := by
          apply sum_congr rfl
          intro k hk
          simp [f, show k ≠ i from fun eq => hi (eq ▸ hk)]
        rw [eq]
        simp [f]
      refine ⟨f, fun k => by unfold f; split <;> simp [ha,he], ?_⟩
      simp_rw [z]
      rw [sum_insert hi]
      exact (add_le_add (le_refl _) b).trans h
    have eq : (∑ j, (1*B i j + u j)^2) + (∑ j, (-1*B i j + u j)^2) =
        2*((∑ j, B i j ^ 2) + (∑ j, u j ^ 2)) := by
      rw [← sum_add_distrib, ← sum_add_distrib, mul_sum]
      apply sum_congr rfl
      intro j _
      ring
    by_cases h : (∑ j, B i j ^ 2) + (∑ j, u j ^ 2) ≤ ∑ j, (1*B i j + u j)^2
    · exact step 1 (by norm_num) h
    · exact step (-1) (by norm_num) (by linarith)

end DeepThought.ObserverModes
