import PhaseAmplify

namespace DeepThought.PhaseSpectrum
open Complex DeepThought.PhaseNerve DeepThought.PhaseAmplify
open DeepThought.PhaseDrift (Reports)
open scoped ComplexConjugate
noncomputable section
variable {m n : ℕ}

def wave (t x : ℝ) : ℂ := exp ((t:ℂ)*x*I)
def amplitude (y : Reports n) (t : ℝ) := ∑ i, wave t (y i)
def triple (y : Reports n) (t : ℝ) := amplitude y t ^ 2 * conj (amplitude y (2*t))

theorem pair (t x y : ℝ) : wave t x * conj (wave t y) = wave t (x-y) := by
  unfold wave
  rw [← exp_conj,← exp_add]
  simp only [map_mul,conj_ofReal,conj_I,ofReal_sub]
  congr 1
  ring

theorem power (y : Reports n) (t : ℝ) :
    (‖amplitude y t‖:ℂ)^2 = ∑ i, ∑ j, wave t (y i-y j) := by
  rw [← ofReal_pow,← normSq_eq_norm_sq,← Complex.mul_conj]
  simp only [amplitude,map_sum,Finset.sum_mul,Finset.mul_sum,pair]
  rw [Finset.sum_comm]

theorem identical (hm : 0 < m) (t : ℝ) :
    ‖amplitude (layout m left) t‖ = ‖amplitude (layout m right) t‖ := by
  have e := (power (layout m left) t).trans
    ((histogram hm (wave t)).trans (power (layout m right) t).symm)
  have h : ‖amplitude (layout m left) t‖^2 = ‖amplitude (layout m right) t‖^2 := by
    exact_mod_cast e
  nlinarith [norm_nonneg (amplitude (layout m left) t),norm_nonneg (amplitude (layout m right) t)]

theorem translate (y : Reports n) (t c : ℝ) :
    triple (fun i => y i+c) t = triple y t := by
  have a (u : ℝ) : amplitude (fun i => y i+c) u = amplitude y u * wave u c := by
    unfold amplitude
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    simp [wave,mul_add,add_mul,exp_add]
  have b : wave t c ^ 2 * conj (wave (2*t) c) = 1 := by
    have h : wave t c ^ 2 = wave (2*t) c := by
      unfold wave
      rw [← exp_nat_mul]
      push_cast
      congr 1
      ring
    rw [h,pair,sub_self]
    simp [wave]
  unfold triple
  rw [a,a,map_mul,mul_pow]
  linear_combination amplitude y t ^ 2 * conj (amplitude y (2*t)) * b

def poly (x : Seven) (z : ℂ) := ∑ i, z^(x i)
def ratio (m : ℕ) (t : ℝ) := exp ((t:ℂ)/(400*m)*I)
def factor (m : ℕ) (t : ℝ) := ∑ j ∈ Finset.range m, ratio m t ^ j

theorem expand (hm : 0 < m) (x : Seven) (t : ℝ) :
    amplitude (layout m x) t = poly x (wave t (1/100)) * factor m t := by
  unfold amplitude poly factor
  rw [← Equiv.sum_comp (finProdFinEquiv (m:=7) (n:=m)),Fintype.sum_prod_type,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_range,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [layout,(locate hm i j).1,(locate hm i j).2,wave,wave,ratio,← exp_nat_mul,
    ← exp_nat_mul,← exp_add,offset]
  push_cast
  congr 1
  ring

def freq : ℝ := 100*Real.pi/3
def root : ℂ := wave freq (1/100)

theorem cube : root^3 = -1 := by
  unfold root wave freq
  rw [← exp_nat_mul,← exp_pi_mul_I]
  push_cast
  congr 1
  ring

theorem realPart : root.re = 1/2 := by
  have e : root = exp (↑(Real.pi/3)*I) := by
    unfold root wave freq
    push_cast
    congr 1
    ring
  rw [e,exp_ofReal_mul_I_re,Real.cos_pi_div_three]

theorem relation : root^2-root+1 = 0 := by
  have e : (root+1)*(root^2-root+1) = 0 := by linear_combination cube
  apply (mul_eq_zero.mp e).resolve_left
  intro h
  have r := congrArg Complex.re h
  norm_num [realPart] at r

theorem harmonic : wave (2*freq) (1/100) = root^2 := by
  unfold root wave
  rw [← exp_nat_mul]
  push_cast
  congr 1
  ring

theorem valueA1 : poly left root = 3+root := by
  norm_num [poly,Fin.sum_univ_succ,left]
  linear_combination (root^10 + root^9 + root^5 + 2*root^4 + 2*root^3 - 2*root - 2) * relation

theorem valueA2 : poly left (root^2) = 2+root := by
  norm_num [poly,Fin.sum_univ_succ,left]
  linear_combination (root^22 + root^21 - root^19 - root^18 + 2*root^16 + 2*root^15 - 2*root^13 - root^12 + root^11 + 3*root^10 + 2*root^9 - 2*root^7 - 2*root^6 + 2*root^4 + 2*root^3 - 2*root - 1) * relation

theorem valueB1 : poly right root = 1+3*root := by
  norm_num [poly,Fin.sum_univ_succ,right]
  linear_combination (root^10 + root^9 - root^7 + 2*root^5 + 3*root^4 + root^3 - 2*root^2 - 2*root) * relation

theorem valueB2 : poly right (root^2) = 2+root := by
  norm_num [poly,Fin.sum_univ_succ,right]
  linear_combination (root^22 + root^21 - root^19 - root^18 + root^16 + root^15 + root^14 + root^10 + root^9 - root^7 - root^6 + 2*root^4 + 2*root^3 - 2*root - 1) * relation

theorem envelope (hm : 0 < m) (t : ℝ) (lo : 0 ≤ t) (hi : t ≤ 2*freq) :
    (m:ℝ)/2 ≤ ‖factor m t‖ := by
  apply le_trans _ ((le_abs_self _).trans (abs_re_le_norm _))
  rw [factor,re_sum]
  calc
    (m:ℝ)/2 = ∑ _j ∈ Finset.range m, (1/2:ℝ) := by simp; ring
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j hj
      have jm : (j:ℝ) ≤ m := by exact_mod_cast (Finset.mem_range.mp hj).le
      have a : (j:ℝ)*(t/(400*m)) ≤ Real.pi/3 := by
        rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
        unfold freq at hi
        nlinarith [mul_le_mul jm hi lo (Nat.cast_nonneg m),mul_nonneg (Nat.cast_nonneg m) Real.pi_pos.le]
      have e : ratio m t ^ j = exp (↑((j:ℝ)*(t/(400*m)))*I) := by
        rw [ratio,← exp_nat_mul]
        push_cast
        congr 1
        ring
      rw [e,exp_ofReal_mul_I_re,← Real.cos_pi_div_three]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]) a

theorem contrast (hm : 0 < m) :
    triple (layout m left) freq - triple (layout m right) freq =
      8 * (2-root) * factor m freq ^ 2 * conj (2+root) * conj (factor m (2*freq)) := by
  unfold triple
  rw [expand hm,expand hm,expand hm,expand hm,harmonic,valueA2,valueB2,
    show wave freq (1/100) = root by rfl,valueA1,valueB1,map_mul]
  linear_combination -8 * factor m freq ^ 2 * conj (2+root) * conj (factor m (2*freq)) * relation

theorem separation (hm : 0 < m) :
    (m:ℝ)^3 ≤ ‖triple (layout m left) freq - triple (layout m right) freq‖ := by
  have a : 1 ≤ ‖2-root‖ := by
    apply le_trans _ ((le_abs_self _).trans (abs_re_le_norm _))
    norm_num [realPart]
  have b : 1 ≤ ‖2+root‖ := by
    apply le_trans _ ((le_abs_self _).trans (abs_re_le_norm _))
    norm_num [realPart]
  have p : 0 < freq := by unfold freq; positivity
  have h := envelope hm freq p.le (by linarith)
  have g := envelope hm (2*freq) (by positivity) le_rfl
  rw [contrast hm,norm_mul,norm_mul,norm_mul,norm_mul,norm_pow,norm_conj,norm_conj]
  have e : ‖(8:ℂ)‖ = 8 := by norm_num
  rw [e]
  calc
    (m:ℝ)^3 = 8 * 1 * ((m:ℝ)/2)^2 * 1 * ((m:ℝ)/2) := by ring
    _ ≤ _ := by gcongr

def normal (y : Reports n) := triple y freq / (n:ℂ)^3

theorem uniformGap (hm : 0 < m) :
    (1:ℝ)/343 ≤ ‖normal (layout m left) - normal (layout m right)‖ := by
  rw [normal,normal,← sub_div,norm_div,norm_pow,Complex.norm_natCast]
  push_cast
  rw [le_div_iff₀ (by positivity)]
  apply le_trans _ (separation hm)
  exact le_of_eq (by ring)

theorem robust (hm : 0 < m) (z : ℂ)
    (h : ‖normal (layout m left) - z‖ < 1/686) :
    1/686 < ‖normal (layout m right) - z‖ := by
  have t := norm_sub_le_norm_sub_add_norm_sub (normal (layout m left)) z
    (normal (layout m right))
  rw [norm_sub_rev z] at t
  linarith [uniformGap hm]

end
end DeepThought.PhaseSpectrum
