import PopulationBudget

namespace DeepThought.FixedWindow
open Real Finset PopulationGain PopulationBudget
noncomputable section
variable {n : ℕ}

/-- The pair dynamics use only the current gain. -/
theorem halves (a b c : ℝ) (lo : 0 ≤ c) (hi : c ≤ 2) :
    cos a-cos b = -2*sin ((a+b)/2)*sin ((a-b)/2) ∧
    |(-c*sin a + -c*sin b)/2| ≤ 2*|sin ((a+b)/2)| ∧
    |(-c*sin a - -c*sin b)/2| ≤ 2*|sin ((a-b)/2)| := by
  let u := (a+b)/2
  let w := (a-b)/2
  have A : a = u+w := by unfold u w; ring
  have B : b = u-w := by unfold u w; ring
  have bound (x y : ℝ) : |-c*sin x*cos y| ≤ 2*|sin x| := by
    rw [abs_mul,abs_mul,abs_neg,abs_of_nonneg lo]
    exact (mul_le_of_le_one_right (by positivity) (abs_cos_le_one y)).trans
      (mul_le_mul_of_nonneg_right hi (abs_nonneg _))
  refine ⟨?_,?_,?_⟩
  · change cos a-cos b = -2*sin u*sin w
    rw [A,B,cos_add,cos_sub]
    ring
  · have e : (-c*sin a + -c*sin b)/2 = -c*sin u*cos w := by
      rw [A,B,sin_add,sin_sub]
      ring
    rw [e]
    exact bound u w
  · have e : (-c*sin a - -c*sin b)/2 = -c*sin w*cos u := by
      rw [A,B,sin_add,sin_sub]
      ring
    rw [e]
    exact bound w u

theorem pairs (hn : 0 < n) (a : Fin n → ℝ) :
    (∑ i, ∑ j, (cos (a i)-cos (a j))^2) = 2*n*variance a := by
  let d := fun i => cos (a i)-(C a-1)
  have p : 0 < (n:ℝ) := by exact_mod_cast hn
  have z : ∑ i, d i = 0 := by
    unfold d C
    rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp
    ring
  have e (i j : Fin n) : (cos (a i)-cos (a j))^2 =
      (d i)^2+(d j)^2-2*d i*d j := by unfold d; ring
  simp_rw [e]
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,z,mul_zero,sub_zero,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold variance d
  ring

/-- Conditional reduction. The scalar comparison remains an analytic lemma. -/
theorem transfer (hn : 0 < n) (s : Flow n) (K x T : ℝ)
    (h : ∀ i j, (cos (s.a x i)-cos (s.a x j))^2 ≤
      K*(∫ t in (0:ℝ)..T, (cos (s.a t i)-cos (s.a t j))^2)) :
    spread s x ≤ K*(∫ t in (0:ℝ)..T, spread s t) := by
  have ca (i : Fin n) : Continuous (fun t => s.a t i) :=
    continuous_iff_continuousAt.mpr fun t => (s.da t i).continuousAt
  let f := fun (i j : Fin n) (t : ℝ) => (cos (s.a t i)-cos (s.a t j))^2
  have cf (i j : Fin n) : Continuous (f i j) := by unfold f; fun_prop
  have r : (∑ i, ∑ j, f i j x) ≤ K*(∫ t in (0:ℝ)..T, ∑ i, ∑ j, f i j t) := by
    rw [intervalIntegral.integral_finsetSum (f := fun i t => ∑ j, f i j t)
      (fun i _ => (continuous_finsetSum _ (fun j _ => cf i j)).intervalIntegrable _ _), mul_sum]
    apply sum_le_sum
    intro i _
    rw [intervalIntegral.integral_finsetSum (f := f i)
      (fun j _ => (cf i j).intervalIntegrable _ _),mul_sum]
    exact sum_le_sum fun j _ => h i j
  have p : 0 < (n:ℝ) := by exact_mod_cast hn
  have e (t : ℝ) : (∑ i, ∑ j, f i j t) = (2*n*n)*spread s t := by
    unfold f spread
    rw [pairs hn]
    field_simp
  simp_rw [e] at r
  rw [intervalIntegral.integral_const_mul] at r
  apply (mul_le_mul_iff_right₀ (show 0 < 2*(n:ℝ)*n by positivity)).mp
  linarith

end
end DeepThought.FixedWindow
