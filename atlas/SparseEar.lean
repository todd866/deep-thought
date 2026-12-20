import Mathlib

namespace DeepThought.SparseEar
noncomputable section
open Complex

def tone (t : ℝ) (j : ℕ) : ℂ := exp (↑(Real.pi * t / 4^j) * I)
def hear (x : ℕ → ℂ) (t : ℝ) := ∑' j, x j * tone t j
def changeAt (x : ℕ → ℂ) (k : ℕ) := hear x (4^k) - hear x 0

theorem chord (u : ℝ) : ‖exp ((u:ℂ)*I) - 1‖ ≤ |u| := by
  have h : ‖exp ((u:ℂ)*I) - 1‖^2 = 2 - 2*Real.cos u := by
    rw [← normSq_eq_norm_sq,normSq_sub,normSq_eq_norm_sq,norm_exp_ofReal_mul_I]
    simp [exp_ofReal_mul_I_re]
    ring
  have s : |Real.sin (u/2)| ≤ |u/2| := Real.abs_sin_le_abs
  have e := Real.cos_two_mul (u/2)
  rw [show 2*(u/2) = u by ring] at e
  have b := pow_le_pow_left₀ (abs_nonneg _) s 2
  rw [sq_abs,sq_abs] at b
  nlinarith [Real.sin_sq_add_cos_sq (u/2),sq_abs u,abs_nonneg u,
    norm_nonneg (exp ((u:ℂ)*I) - 1)]

theorem silent (k j : ℕ) (lt : j < k) : tone (4^k) j = 1 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (show j+1 ≤ k from lt)
  rw [tone,exp_eq_one_iff]
  refine ⟨2*4^m,?_⟩
  rw [pow_add,pow_succ]
  push_cast
  field_simp
  ring

theorem flip (k : ℕ) : tone (4^k) k = -1 := by
  unfold tone
  rw [mul_div_cancel_right₀ _ (by positivity), exp_pi_mul_I]

theorem small (k j : ℕ) : ‖tone (4^k) (j+(k+1)) - 1‖ ≤
    (Real.pi/4)*(1/4:ℝ)^j := by
  apply (chord _).trans
  rw [abs_of_pos (by positivity),pow_add,pow_succ,div_pow,one_pow]
  exact le_of_eq (by field_simp)

theorem audible (x : ℕ → ℂ) (hx : Summable x) (t : ℝ) :
    Summable (fun j => x j * tone t j) := by
  apply Summable.of_norm
  simpa only [tone,norm_mul,norm_exp_ofReal_mul_I,mul_one] using hx.norm

theorem increment (x : ℕ → ℂ) (hx : Summable x) (k : ℕ) :
    HasSum (fun j => x j * (tone (4^k) j - 1)) (changeAt x k) := by
  simpa only [changeAt,hear,mul_sub,mul_one,show tone 0 = fun _ => 1 by
    funext j; simp [tone]] using
    (audible x hx (4^k)).hasSum.sub (audible x hx 0).hasSum

theorem remainder (x : ℕ → ℂ) (hx : Summable x) (k : ℕ)
    (M : ℝ) (bound : ∀ j, ‖x j‖ ≤ M) :
    ‖changeAt x k + 2*x k‖ ≤ Real.pi/3*M := by
  let f := fun j => x j * (tone (4^k) j - 1)
  have h : HasSum f (changeAt x k) := increment x hx k
  have ht := (summable_nat_add_iff (f:=f) (k+1)).mpr h.summable
  have p : (∑ j ∈ Finset.range (k+1), f j) = -2*x k := by
    rw [Finset.sum_range_succ,Finset.sum_eq_zero]
    · simp [f,flip]
      ring
    · intro j hj
      simp [f,silent k j (Finset.mem_range.mp hj)]
  have q := (ht.hasSum.sum_range_add).unique h
  rw [p] at q
  have r : HasSum (fun j => f (j+(k+1))) (changeAt x k + 2*x k) := by
    rw [← q]
    convert ht.hasSum using 1
    ring
  have g := (hasSum_geometric_of_lt_one (r:=(1/4:ℝ)) (by norm_num) (by norm_num)).mul_left
    (M*(Real.pi/4))
  rw [show Real.pi/3*M = M*(Real.pi/4)*(1-1/4)⁻¹ by ring]
  apply r.norm_le_of_bounded g
  intro j
  unfold f
  rw [norm_mul,mul_assoc]
  exact mul_le_mul (bound _) (small k j) (norm_nonneg _) ((norm_nonneg _).trans (bound 0))

theorem stability (x : ℕ → ℂ) (hx : Summable x) (E B : ℝ) (observed : ℕ → Prop)
    (data : ∀ k, observed k → ‖changeAt x k‖ ≤ E)
    (tail : ∀ k, ¬ observed k → ‖x k‖ ≤ B) (j : ℕ) :
    ‖x j‖ ≤ max B (E/(2-Real.pi/3)) := by
  let S := Set.range (fun k => ‖x k‖)
  let M := sSup S
  have hb : BddAbove S := by
    refine ⟨∑' k, ‖x k‖, ?_⟩
    rintro _ ⟨k,rfl⟩
    exact hx.norm.le_tsum k (fun _ _ => norm_nonneg _)
  have bound (k : ℕ) : ‖x k‖ ≤ M := le_csSup hb ⟨k,rfl⟩
  have h : M ≤ max B ((E+Real.pi/3*M)/2) := by
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨k,rfl⟩
    by_cases seen : observed k
    · apply le_max_of_le_right
      have t := norm_sub_le (changeAt x k + 2*x k) (changeAt x k)
      rw [add_sub_cancel_left,norm_mul,norm_ofNat] at t
      linarith [data k seen,remainder x hx k M bound]
    · exact le_max_of_le_left (tail k seen)
  apply (bound j).trans
  rcases le_max_iff.mp h with a|a
  · exact le_max_of_le_left a
  · apply le_max_of_le_right
    rw [le_div_iff₀ (by linarith [Real.pi_lt_four])]
    linarith

theorem subtract (x y : ℕ → ℂ) (hx : Summable x) (hy : Summable y) (t : ℝ) :
    hear (x-y) t = hear x t - hear y t := by
  simp only [hear,Pi.sub_apply,sub_mul]
  exact (audible x hx t).tsum_sub (audible y hy t)

theorem identify (x y : ℕ → ℂ) (hx : Summable x) (hy : Summable y)
    (start : hear x 0 = hear y 0) (reads : ∀ k : ℕ, hear x (4^k) = hear y (4^k)) :
    x = y := by
  have h (k : ℕ) (_ : True) : ‖changeAt (x-y) k‖ ≤ 0 := by
    rw [changeAt,subtract _ _ hx hy,subtract _ _ hx hy,start,reads]
    simp
  funext j
  have a := stability (x-y) (hx.sub hy) 0 0 (fun _ => True) h (by simp) j
  simpa [sub_eq_zero] using a

theorem finiteWindow (x y : ℕ → ℂ) (hx : Summable x) (hy : Summable y)
    (N : ℕ) (ε B : ℝ) (start : ‖hear x 0 - hear y 0‖ ≤ ε)
    (reads : ∀ k : ℕ, k < N → ‖hear x (4^k) - hear y (4^k)‖ ≤ ε)
    (tail : ∀ k, N ≤ k → ‖x k - y k‖ ≤ B) (j : ℕ) :
    ‖x j - y j‖ ≤ max B (2*ε/(2-Real.pi/3)) := by
  apply stability (x-y) (hx.sub hy) (2*ε) B (fun k => k < N) _ _ j
  · intro k h
    rw [changeAt,subtract _ _ hx hy,subtract _ _ hx hy]
    exact (norm_sub_le _ _).trans (by linarith [reads k h])
  · intro k h
    exact tail k (le_of_not_gt h)

theorem collision (k : ℕ) (t : ℝ) (a : ℂ) :
    ‖a * (tone t k - tone t (k+1))‖ ≤ ‖a‖ * (3*Real.pi*|t|/(4*4^k)) := by
  let u := Real.pi*t/4^k
  let v := Real.pi*t/4^(k+1)
  have e : tone t k - tone t (k+1) = (exp (↑(u-v)*I)-1)*tone t (k+1) := by
    change exp (↑u*I) - exp (↑v*I) = (exp (↑(u-v)*I)-1)*exp (↑v*I)
    rw [sub_mul,← exp_add,one_mul,ofReal_sub,sub_mul,sub_add_cancel]
  rw [norm_mul,e,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [tone,norm_exp_ofReal_mul_I,mul_one]
  apply (chord _).trans
  rw [show u-v = (3*Real.pi/(4*4^k))*t by
    unfold u v
    rw [pow_succ]
    field_simp
    ring,abs_mul,abs_of_pos (by positivity : 0 < 3*Real.pi/(4*4^k))]
  exact le_of_eq (by ring)

theorem envelope (x : ℕ → ℂ) (h : ∀ k, ‖x k‖ ≤ (1/2:ℝ)^k) : Summable x :=
  Summable.of_norm ((hasSum_geometric_of_lt_one (r:=(1/2:ℝ)) (by norm_num)
    (by norm_num)).summable.of_nonneg_of_le (fun _ => norm_nonneg _) h)

end
end DeepThought.SparseEar
