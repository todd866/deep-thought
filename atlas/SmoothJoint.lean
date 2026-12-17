import HiddenJoint

namespace DeepThought.SmoothJoint
open Finset
noncomputable section

/-- Matching cumulative masses bounds displacement when the target has a floor. -/
theorem fibre (F G : ℝ → ℝ) (x y h e : ℝ)
    (matched : F x = G y) (close : |F x - G x| ≤ h*e)
    (floor : ∀ u v, u ≤ v → (v-u)/4 ≤ G v - G u) :
    |y-x| ≤ 4*h*e := by
  rw [matched] at close
  rcases le_total x y with a | a
  · rw [abs_of_nonneg (sub_nonneg.mpr a)]
    linarith [floor x y a, (abs_le.mp close).2]
  · rw [abs_of_nonpos (sub_nonpos.mpr a)]
    linarith [floor y x a, (abs_le.mp close).1]

theorem prefixStep (a b e : ℝ) (ha : |a| ≤ e) (hb : |b| ≤ e) :
    |a-b| ≤ 2*e := by
  linarith [abs_sub a b]

theorem positive (f old adj : ℝ) (hf : 1/2 ≤ f)
    (ho : |old| ≤ 1/8) (ha : |adj| ≤ 1/8) : 1/4 ≤ f + old + adj := by
  linarith [(abs_le.mp ho).1, (abs_le.mp ha).1]

/-- Correcting the final child preserves the parent average. -/
theorem balanced {n : ℕ} (a : Fin n → ℝ) (q : ℝ) (h : ∀ i, |a i| ≤ q) :
    (∑ i, a i) + (-(∑ i, a i)) = 0 ∧ |-(∑ i, a i)| ≤ (n:ℝ)*q := by
  refine ⟨add_neg_cancel _, ?_⟩
  rw [abs_neg]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa using (sum_le_sum (s := univ) (fun i _ => h i))

/-- Sum of squared side times the remaining-depth precision factor. -/
def drift : ℕ → ℝ
  | 0 => 0
  | n+1 => (1/8:ℝ)^(n+1) + drift n / 4

theorem exactDrift (n : ℕ) : drift n = (1/4:ℝ)^n - (1/8:ℝ)^n := by
  induction n with
  | zero => norm_num [drift]
  | succ n ih =>
    rw [drift, ih, pow_succ, pow_succ]
    ring

theorem driftBound (n : ℕ) : drift n ≤ (1/4:ℝ)^n := by
  rw [exactDrift]
  exact sub_le_self _ (by positivity)

end
end DeepThought.SmoothJoint
